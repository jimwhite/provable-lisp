import ACL2.Spec
import ACL2.Model
import ACL2.Ordinal
import ACL2.Sound

/-! The result, and what it rests on. -/

/-- info: 'ACL2.Model.acl2_has_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ACL2.Model.acl2_has_model
