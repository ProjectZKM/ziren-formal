import Std

/-! A strict decoder for the three legacy samples. All ABI words and nested
calls are reconstructed and compared with the observed bytes, including
selectors, dynamic offsets, lengths and padding. -/
namespace Metis.Mainnet.Legacy

structure Bytes where
  size : Nat
  value : Nat
  deriving DecidableEq

def Bytes.append (a b : Bytes) : Bytes :=
  ⟨a.size + b.size, a.value * 256 ^ b.size + b.value⟩

def Bytes.word (b : Bytes) (offset : Nat) : Nat :=
  (b.value / 256 ^ (b.size - offset - 32)) % 256 ^ 32

def words (xs : List Nat) : Bytes :=
  xs.foldl (fun s n => s.append ⟨32, n⟩) ⟨0, 0⟩

def call (selector : Nat) (xs : List Nat) : Bytes :=
  (Bytes.mk 4 selector).append (words xs)

def dynamic (head body : Bytes) : Bytes :=
  ((head.append (words [body.size])).append body).append ⟨(32 - body.size % 32) % 32, 0⟩

structure Log where
  emitter : Nat
  topics : List Nat
  data : Bytes
  deriving DecidableEq

structure Tx where
  chain : Nat
  height : Nat
  status : Nat
  sender : Nat
  target : Nat
  input : Bytes
  logs : List Log
  token : Nat
  owner : Nat
  balanceBefore : Nat
  balanceAfter : Nat
  -- Actual L1 escrow holdings or L2 representation supply.
  totalBefore : Nat
  totalAfter : Nat

structure Lock where
  tx : Tx
  earlier : Log
  recordedBefore : Nat
  recordedAfter : Nat

structure Relay where
  tx : Tx
  l1Block : Nat
  timestamp : Nat
  origin : Nat
  nonce : Nat

def l1 := 0x3980c9ed79d2c191a89e02fa3529c60ed6e9c04b
def l2 := 0x4200000000000000000000000000000000000010
def originBridge := 0x081d1101855bd523ba69a9794e0217f0db6323ff
def relay := 0x4200000000000000000000000000000000000007
def queue := 0x56a76bcc92361f6df8d75476fed8843edc70e1c9
def link := 0x514910771af9ca656af840dff83e8264ecf986ca
def wrapped := 0xf5f66d5daa89c090a7afa10e6c1553b2887a9a33
def tether := 0xdac17f958d2ee523a2206206994597c13d831ec7
def usdt := 0xbb06dca3ae6887fabf931640f67cab3e3a16f4dc
def sent := 0x678d1db16886696652bddc90d68217be474de2ce959bf7383cb63eaa8c6f1afa

def transfer (token sender recipient amount : Nat) : Log :=
  ⟨token, [0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef,
    sender, recipient], words [amount]⟩

def amount (d : Lock) := d.tx.input.word (4 + 4 * 32)
def recipient (d : Lock) := d.tx.input.word (4 + 3 * 32)
def burned (w : Tx) := w.input.word (4 + 2 * 32)

def linked (d : Lock) (m : Relay) : Bool :=
  let a := amount d
  let who := recipient d
  let payer := d.tx.sender
  let gas := d.tx.input.word (4 + 5 * 32)
  let payload := call 0x662a633a [link, wrapped, payer, who, a, 192, 0]
  let message := dynamic (call 0xcbd4ece9 [l2, l1, 128, m.nonce]) payload
  let queued := dynamic (words [1088, gas, 128, m.timestamp]) m.tx.input
  let sentData := dynamic (words [l1, 160, m.nonce, gas, 1088]) payload
  let info := words [who, a, 96, 0]
  d.tx.chain == 1 && d.tx.status == 1 && d.tx.target == l1 &&
  d.tx.input == call 0xef808be2 [1088, link, wrapped, who, a, gas, 224, 0] &&
  d.tx.token == link && d.tx.owner == payer && m.tx.chain == 1088 && m.tx.status == 1 &&
  m.tx.sender == 0 && m.tx.target == relay && m.tx.input == message &&
  m.l1Block == d.tx.height && m.tx.token == wrapped && m.tx.owner == who &&
  d.tx.logs == [
    transfer link payer l1 a,
    ⟨queue, [0x6afbb2eaf0241302d1ab6244dff35383c745f31ee1f878e9052d510baeb42506,
      m.origin, relay, m.nonce], queued⟩,
    ⟨originBridge, [sent, l2], sentData⟩,
    ⟨l1, [0xc333b5c3e71358b85edbb94334230ac00644c26af29851f9034a7105eb84b077], words [1088]⟩,
    ⟨l1, [0x718594027abd4eaed59f95162563e0cc6d0e8d5b86b1c7be8b1b0ac3343d0396,
      link, wrapped, payer], info⟩] &&
  m.tx.logs == [
    transfer wrapped 0 who a,
    ⟨wrapped, [0x0f6798a560793a54c3bcfe86a93cde1e73087d944c0ea20544137d4121396885, who], words [a]⟩,
    ⟨l2, [0xb0444523268717a02698be47d0803aa7468c00acbed2f8bd93a0459cde61dd89,
      link, wrapped, payer], info⟩,
    ⟨relay, [0x4641df4a962071e12719d8c8c8e5ac7fc4d97b927346a3d7a335b1f7517e133c,
      0xaf72028422dd3535e7ac9b447c64e906e1f5b9566b0372e5afa009bac5713765], ⟨0, 0⟩⟩]

def linkBalances (d : Lock) (m : Relay) : Bool :=
  let a := amount d
  let extra := d.earlier.data.value
  d.earlier == transfer link 0x8f10b468b06c6fd214b65f87778827f7d113f996 d.tx.sender extra &&
  d.tx.balanceBefore + extra == d.tx.balanceAfter + a &&
  d.tx.totalAfter == d.tx.totalBefore + a &&
  d.recordedAfter == d.recordedBefore + a &&
  d.recordedBefore == m.tx.totalBefore && d.recordedAfter == m.tx.totalAfter &&
  m.tx.totalAfter == m.tx.totalBefore + a && m.tx.balanceAfter == m.tx.balanceBefore + a

def withdrawalPayload (w : Tx) : Bytes :=
  call 0x6cebdc45 [1088, tether, usdt, w.sender, w.input.word 36, burned w, 224, 0]

def withdrawalAtNonce (w : Tx) (nonce : Nat) : Bool :=
  let a := burned w
  let who := w.input.word (4 + 32)
  let request := dynamic (words [l2, 160, nonce, 0, 1]) (withdrawalPayload w)
  w.chain == 1088 && w.status == 1 && w.target == l2 && w.owner == w.sender && w.token == usdt &&
  w.input == call 0xa3a79548 [usdt, who, a, 0, 160, 0] &&
  w.logs == [
    transfer usdt w.sender 0 a,
    ⟨usdt, [0xcc16f5dbb4873280815c1ee09dbd06736cffcc184412cf7a71a0fdb75d397ca5, w.sender], words [a]⟩,
    ⟨relay, [sent, l1], request⟩,
    ⟨l2, [0x73d170910aba9e6d50b102db522b1dbcd796216f5128b445aa2135272886497e,
      tether, usdt, w.sender], words [who, a, 96, 0]⟩] &&
  w.balanceBefore == w.balanceAfter + a && w.totalBefore == w.totalAfter + a

/-- Keep the original burn-only evidence bound to its observed nonce. -/
def withdrawal (w : Tx) : Bool := withdrawalAtNonce w 0x1a7d2

theorem same_delta (d : Lock) (m : Relay) (checked : linkBalances d m = true) :
    d.tx.totalAfter + m.tx.totalBefore = d.tx.totalBefore + m.tx.totalAfter ∧
    d.tx.totalAfter + d.recordedBefore = d.tx.totalBefore + d.recordedAfter := by
  simp only [linkBalances, Bool.and_eq_true, Nat.beq_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨_, escrow⟩, recorded⟩, _⟩, _⟩, minted⟩, _⟩ := checked
  rw [escrow, minted, recorded]
  exact ⟨Nat.add_right_comm _ _ _ |>.trans (Nat.add_assoc _ _ _),
    Nat.add_right_comm _ _ _ |>.trans (Nat.add_assoc _ _ _)⟩

theorem burn_delta (w : Tx) (checked : withdrawal w = true) :
    w.balanceBefore = w.balanceAfter + burned w ∧ w.totalBefore = w.totalAfter + burned w := by
  simp only [withdrawal, withdrawalAtNonce, Bool.and_eq_true, Nat.beq_eq_true_eq] at checked
  exact ⟨checked.1.2, checked.2⟩

end Metis.Mainnet.Legacy
