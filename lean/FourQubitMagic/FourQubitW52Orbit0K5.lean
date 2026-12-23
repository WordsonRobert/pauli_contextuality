module

public import FourQubitMagic.FourQubitW52Orbit0

public section

namespace FourQubitMagic

namespace FourQubitCD

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
lemma checkOrb0K5Cover_ok : checkOrb0K5Cover = true := by decide +kernel

end FourQubitCD

end FourQubitMagic
