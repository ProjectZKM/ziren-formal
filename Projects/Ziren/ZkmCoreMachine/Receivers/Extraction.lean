-- Generated from the pinned Ziren AIR by Receivers/check.py.
import ZirenDet.Chips.SyscallCore
import ZirenDet.Chips.SyscallPrecompile
import ZirenDet.Chips.SysLinux

namespace ZirenDet.Receivers
open ZirenDet

/-- The witness of a real row of the `SyscallCore` chip. -/
abbrev CoreRow := Chips.SyscallCore.SyscallCore.W

/-- The witness of a real row of the `SyscallPrecompile` chip. -/
abbrev TableRow := Chips.SyscallPrecompile.SyscallPrecompile.W

/-- The witness of a real row of the `SysLinux` chip. -/
abbrev LinuxRow := Chips.SysLinux.SysLinux.W

/-- The Syscall tuple that the row receives from the instruction. -/
def coreCall (w : CoreRow) : F × List F :=
  (1, [w.v0, w.v1, w.v2, w.v3, w.v4, w.v5, w.v6, w.v9])

/-- The SyscallResult tuple that the row receives from the instruction. -/
def coreResult (w : CoreRow) : F × List F :=
  (w.v9, [w.v0, w.v1, w.v7, w.v8, w.v3, w.v4, w.v5, w.v6])

/-- The Syscall tuple that the row sends to the other shards. -/
def coreForward (w : CoreRow) : F × List F :=
  (1, [w.v0, w.v1, w.v2, w.v3, w.v4, w.v5, w.v6])

/-- The SyscallResult tuple that the row sends to the other shards. -/
def coreReturn (w : CoreRow) : F × List F :=
  (1, [w.v0, w.v1, w.v2, w.v7, w.v8])

/-- The Syscall tuple that the row receives from the other shards. -/
def tableForward (w : TableRow) : F × List F :=
  (1, [w.v0, w.v1, w.v2, w.v3, w.v4, w.v5, w.v6])

/-- The SyscallResult tuple that the row receives from the other shards. -/
def tableReturn (w : TableRow) : F × List F :=
  (1, [w.v0, w.v1, w.v2, w.v7, w.v8])

/-- The Syscall tuple that the row sends to the chip of the call. -/
def tableCall (w : TableRow) : F × List F :=
  (1, [w.v0, w.v1, w.v2, w.v3 + w.v4 * 65536, w.v5 + w.v6 * 65536])

/-- The SyscallResult tuple that the row sends to the chip of the call. -/
def tableResult (w : TableRow) : F × List F :=
  (w.v9, [w.v0, w.v1, w.v7, w.v8, w.v3, w.v4, w.v5, w.v6])

/-- The Syscall tuple that the row receives. -/
def linuxCall (w : LinuxRow) : F × List F :=
  (1, [w.v0, w.v1, w.v2, w.v3 + w.v4 * 256 + w.v5 * 65536 + w.v6 * 16777216, w.v7 + w.v8 * 256 +
    w.v9 * 65536 + w.v10 * 16777216])

/-- The SyscallResult tuple that the row receives. -/
def linuxResult (w : LinuxRow) : F × List F :=
  (1, [w.v0, w.v1, w.v11 + w.v12 * 256, w.v13 + w.v14 * 256, w.v3 + w.v4 * 256, w.v5 + w.v6 * 256,
    w.v7 + w.v8 * 256, w.v9 + w.v10 * 256])

/-- Memory tuples consumed by the row, with their multiplicities. -/
def linuxSends (w : LinuxRow) : List (F × List F) :=
  [(w.v50, [w.v23, w.v24, 34, w.v15, w.v16, w.v17, w.v18]),
   (w.v56, [w.v23, w.v24, 6, w.v15, w.v16, w.v17, w.v18]),
   (w.v103, [w.v23, w.v24, 35, w.v15, w.v16, w.v17, w.v18]),
   (1, [w.v36, w.v37, 7, w.v28, w.v29, w.v30, w.v31])]

/-- Memory tuples produced by the row, with their multiplicities. -/
def linuxReceives (w : LinuxRow) : List (F × List F) :=
  [(w.v50, [w.v0, w.v1, 34, w.v19, w.v20, w.v21, w.v22]),
   (w.v56, [w.v0, w.v1, 6, w.v19, w.v20, w.v21, w.v22]),
   (w.v103, [w.v0, w.v1, 35, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, w.v1, 7, w.v32, w.v33, w.v34, w.v35])]

end ZirenDet.Receivers
