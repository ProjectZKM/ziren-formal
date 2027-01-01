-- [zkm_decode]: external functions.
-- Seeded by hax from Extraction/FunsExternal_Template.lean: fill the holes.
-- hax never modifies this file; after re-extraction, compare it against the
-- regenerated template to see what changed.
module
public import Aeneas
public import CoreModels
public import Projects.Ziren.ZkmCoreMachine.Decode.Generated.Types
@[expose] public section
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/
set_option maxHeartbeats 1000000

/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/
set_option maxRecDepth 2048
open zkm_decode

/-- Model of `u32::overflowing_shl` of the Rust core library, which `CoreModels` lacks: the value
shifted by the amount modulo 32, and whether the amount was 32 or more. -/
def core.num.U32.overflowing_shl (x : Std.U32) (s : Std.U32) : RustM (Std.U32 × Bool) :=
  .ok (Aeneas.Std.core.num.U32.wrapping_shl x s, decide (32 ≤ s.val))
