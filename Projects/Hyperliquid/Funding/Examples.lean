import Projects.Hyperliquid.Funding.Proofs

/-! Exact regression checks for standard BTC funding. -/
namespace Hyperliquid.Funding.Examples

-- Published example, completing the hourly conversion and signed payment.
private def quoted : Prices := ⟨10_000_000_000, 10_100_000_000, 10_101_000_000⟩
example : sample .towardZero quoted = some 10_000_000_000_000_000 ∧
    rate8 10_000_000_000_000_000 = 9_500_000_000_000_000 ∧
    hourlyRate .towardZero 10_000_000_000_000_000 = 1_187_500_000_000_000 ∧
    payment .towardZero 1_000_000 quoted.oracle 1_187_500_000_000_000 = -118_750_000 := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
example : fromSamples .towardZero (List.replicate 720 quoted) = some 1_187_500_000_000_000 := by
  decide +kernel

example : fromSamples .towardZero (List.replicate 719 quoted) = none ∧
    fromSamples .towardZero (List.replicate 721 quoted) = none ∧
    sample .ceil ⟨0, 1, 1⟩ = none ∧
    sample .floor ⟨100, 90, 99⟩ = some (-10_000_000_000_000_000) ∧
    sample .nearestAway ⟨100, 99, 101⟩ = some 0 := by decide +kernel

example : hourlyRate .floor (-400_000_000_000_000) = 12_500_000_000_000 ∧
    hourlyRate .floor (-400_000_000_000_008) = 12_499_999_999_999 ∧
    hourlyRate .ceil 600_000_000_000_000 = 12_500_000_000_000 ∧
    hourlyRate .ceil 600_000_000_000_008 = 12_500_000_000_001 ∧
    hourlyRate .floor (-rateScale) = -5_000_000_000_000_000 ∧
    hourlyRate .ceil rateScale = 5_000_000_000_000_000 := by decide

private def base : Int := 12_500_000_000_000
example : payment .floor 1 4_000_000_000 base = -1 ∧
    payment .ceil 1 4_000_000_000 base = 0 ∧
    payment .towardZero 1 4_000_000_000 base = 0 ∧
    payment .nearestAway 1 4_000_000_000 base = -1 ∧
    payment .nearestAway (-1) 4_000_000_000 base = 1 ∧
    payment .floor 100_000 40_000_000_000 (-base) = 500_000 ∧
    payment .floor (-100_000) 40_000_000_000 (-base) = -500_000 ∧
    payment .ceil 0 40_000_000_000 base = 0 ∧
    payment .ceil 100_000 40_000_000_000 0 = 0 := by decide

private def s : Account := ⟨3_599_998, 1_000_000⟩
private def x : Snapshot := ⟨3_600_000, 100_000, 40_000_000_000, 90_000_000_000, base⟩
example : advance .floor s 3_599_999 none = some ⟨3_599_999, 1_000_000⟩ ∧
    advance .floor s 3_599_999 (some x) = none ∧
    advance .floor s 3_600_000 (some x) = some ⟨3_600_000, 500_000⟩ ∧
    advance .floor s 3_600_090 (some x) = some ⟨3_600_090, 500_000⟩ ∧
    advance .floor ⟨3_600_000, 500_000⟩ 3_600_090 (some x) = none ∧
    advance .floor s 3_600_000 none = none ∧
    advance .floor s 3_599_997 none = none ∧
    advance .floor s 7_200_000 (some x) = none := by decide

example : advance .floor s hourMs (some { x with boundary := hourMs + 3 }) = none ∧
    advance .floor s hourMs (some { x with oracle := 0 }) = none ∧
    advance .floor s hourMs (some { x with rate := cap + 1 }) = none ∧
    advance .floor s hourMs (some { x with rate := -cap - 1 }) = none ∧
    advance .floor s hourMs (some { x with rate := cap }) = some ⟨hourMs, -199_000_000⟩ ∧
    advance .floor s hourMs (some { x with rate := -cap }) = some ⟨hourMs, 201_000_000⟩ := by decide

end Hyperliquid.Funding.Examples
