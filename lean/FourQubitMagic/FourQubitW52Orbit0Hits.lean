module

public import FourQubitMagic.FourQubitW52Orbit0
import FourQubitMagic.FourQubitW52Orbit0Hits1
import FourQubitMagic.FourQubitW52Orbit0Hits2
import FourQubitMagic.FourQubitW52Orbit0Hits3

public section

namespace FourQubitMagic

namespace FourQubitCD

private lemma list_all_of_three_chunks {α : Type*} (L : List α) (f : α → Bool)
    (h1 : (L.take 45).all f = true)
    (h2 : ((L.drop 45).take 45).all f = true)
    (h3 : (L.drop 90).all f = true) : L.all f = true := by
  rw [← List.take_append_drop 45 L, List.all_append, h1, Bool.true_and,
      ← List.take_append_drop 45 (L.drop 45), List.all_append, h2, Bool.true_and,
      List.drop_drop]
  exact h3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private lemma checkOrb0Hits_blocks9 :
    (let blkMasks := (List.range 4).map fun b =>
      (List.range 36).foldl (fun m i => if orb0_blk.getD i 99 == b then m ||| (1 <<< i) else m) 0
     (List.range 4).all fun b =>
      let (spId, us) := orb0_blocks9.getD b (0, [])
      orb0_checkHitsSp42 (blkMasks.getD b 0) spId us) = true := by decide +kernel

private lemma bool_and_true {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by
  rw [ha, hb]; rfl

set_option maxRecDepth 20000 in
lemma checkOrb0Hits_ok : checkOrb0Hits = true := by
  delta checkOrb0Hits
  dsimp only
  exact bool_and_true checkOrb0Hits_blocks9
    (list_all_of_three_chunks orb0_canonK5 _
      checkOrb0Hits_part1 checkOrb0Hits_part2 checkOrb0Hits_part3)

end FourQubitCD

end FourQubitMagic
