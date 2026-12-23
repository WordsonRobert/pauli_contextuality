module

public import FourQubitMagic.FourQubitW52Orbit0

public section

namespace FourQubitMagic

namespace FourQubitCD

private lemma list_all_take_drop {α : Type*} (k : Nat) (L : List α) (f : α → Bool)
    (h1 : (L.take k).all f = true) (h2 : (L.drop k).all f = true) : L.all f = true := by
  rw [← List.take_append_drop k L, List.all_append, h1, h2]; rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma checkOrb0Hits_part2_a :
    ((((orb0_canonK5.drop 45).take 45).take 15).all fun (m, spId, us) => orb0_checkHitsSp42 m spId us) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma checkOrb0Hits_part2_b :
    (((((orb0_canonK5.drop 45).take 45).drop 15).take 15).all fun (m, spId, us) => orb0_checkHitsSp42 m spId us) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma checkOrb0Hits_part2_c :
    (((((orb0_canonK5.drop 45).take 45).drop 15).drop 15).all fun (m, spId, us) => orb0_checkHitsSp42 m spId us) = true := by decide +kernel

lemma checkOrb0Hits_part2 :
    (((orb0_canonK5.drop 45).take 45).all fun (m, spId, us) => orb0_checkHitsSp42 m spId us) = true :=
  list_all_take_drop 15 _ _ checkOrb0Hits_part2_a
    (list_all_take_drop 15 _ _ checkOrb0Hits_part2_b checkOrb0Hits_part2_c)

end FourQubitCD

end FourQubitMagic
