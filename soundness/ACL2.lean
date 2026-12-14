import ACL2.Spec
import ACL2.Model
import ACL2.Ordinal
import ACL2.Sound
import ACL2.Encoding

/-! The result, and what it rests on. -/

/-- info: 'ACL2.Model.acl2_has_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ACL2.Model.acl2_has_model

/-- info: 'ACL2.Encoding.enc_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ACL2.Encoding.enc_injective
