import TreeClosure.Sufficiency
import TreeClosure.Simon
import TreeClosure.Stabilizers
/-! The criterion: an algebra is path-definable iff (S) and (N) hold. -/

theorem full : OneLayer.MainStatement := main Cited.stabiliserCover Cited.simonPaths
