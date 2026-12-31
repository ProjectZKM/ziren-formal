import Projects.BitcoinStarkVerifier.WhirGc.Generated.Cases

/-! The Lean translator emits the circuit of the pinned Rust `translate` for
every recorded tape, wire by wire up to the fingerprint. -/
namespace BitcoinTape

theorem translator_match : ∀ c ∈ cases, c.run = c.result := by decide +kernel

end BitcoinTape
