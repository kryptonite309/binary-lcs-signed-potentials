import CarryChecks
import J8Start
import J8Part0
import J8Part1
import J8Part2
import J8Part3
import J8Part4
import J8Part5
import J8Part6
import J8Part7
import J8Part8
import J8Part9
import J8Part10
import J8Part11
import J8Part12
import J8Part13
import J8Part14
import J8Part15
import J8Part16
import J8Part17
import J8Part18
import J8Part19
import J8Part20
import J8Part21
import J8Part22
import J8Part23
import J8Part24
import J8Part25
import J8Part26
import J8Part27
import J8Part28
import J8Part29
import J8Part30
import J8Part31
import J8Part32
import J8Part33
import J8Part34
import J8Part35
import J8Part36
import J8Part37
import J8Part38
import J8Part39
import J8Part40
import J8Part41
import J8Part42
import J8Part43
import J8Part44
import J8Part45
import J8Part46
import J8Part47
import J8Part48
import J8Part49
import J8Part50
import J8Part51
import J8Part52
import J8Part53
import J8Part54
import J8Part55
import J8Part56
import J8Part57
import J8Part58
import J8Part59
import J8Part60
import J8Part61
import J8Part62
import J8Part63
namespace C31.J8
open Filter Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option pp.fullNames true
set_option pp.privateNames true
theorem allRows : t.Span 0 66394558 :=
  (Carry.join t (Carry.join t (Carry.join t (Carry.join t (Carry.join t (Carry.join t (Carry.sound t ready0) (Carry.sound t ready1)) (Carry.join t (Carry.sound t ready2) (Carry.sound t ready3))) (Carry.join t (Carry.join t (Carry.sound t ready4) (Carry.sound t ready5)) (Carry.join t (Carry.sound t ready6) (Carry.sound t ready7)))) (Carry.join t (Carry.join t (Carry.join t (Carry.sound t ready8) (Carry.sound t ready9)) (Carry.join t (Carry.sound t ready10) (Carry.sound t ready11))) (Carry.join t (Carry.join t (Carry.sound t ready12) (Carry.sound t ready13)) (Carry.join t (Carry.sound t ready14) (Carry.sound t ready15))))) (Carry.join t (Carry.join t (Carry.join t (Carry.join t (Carry.sound t ready16) (Carry.sound t ready17)) (Carry.join t (Carry.sound t ready18) (Carry.sound t ready19))) (Carry.join t (Carry.join t (Carry.sound t ready20) (Carry.sound t ready21)) (Carry.join t (Carry.sound t ready22) (Carry.sound t ready23)))) (Carry.join t (Carry.join t (Carry.join t (Carry.sound t ready24) (Carry.sound t ready25)) (Carry.join t (Carry.sound t ready26) (Carry.sound t ready27))) (Carry.join t (Carry.join t (Carry.sound t ready28) (Carry.sound t ready29)) (Carry.join t (Carry.sound t ready30) (Carry.sound t ready31)))))) (Carry.join t (Carry.join t (Carry.join t (Carry.join t (Carry.join t (Carry.sound t ready32) (Carry.sound t ready33)) (Carry.join t (Carry.sound t ready34) (Carry.sound t ready35))) (Carry.join t (Carry.join t (Carry.sound t ready36) (Carry.sound t ready37)) (Carry.join t (Carry.sound t ready38) (Carry.sound t ready39)))) (Carry.join t (Carry.join t (Carry.join t (Carry.sound t ready40) (Carry.sound t ready41)) (Carry.join t (Carry.sound t ready42) (Carry.sound t ready43))) (Carry.join t (Carry.join t (Carry.sound t ready44) (Carry.sound t ready45)) (Carry.join t (Carry.sound t ready46) (Carry.sound t ready47))))) (Carry.join t (Carry.join t (Carry.join t (Carry.join t (Carry.sound t ready48) (Carry.sound t ready49)) (Carry.join t (Carry.sound t ready50) (Carry.sound t ready51))) (Carry.join t (Carry.join t (Carry.sound t ready52) (Carry.sound t ready53)) (Carry.join t (Carry.sound t ready54) (Carry.sound t ready55)))) (Carry.join t (Carry.join t (Carry.join t (Carry.sound t ready56) (Carry.sound t ready57)) (Carry.join t (Carry.sound t ready58) (Carry.sound t ready59))) (Carry.join t (Carry.join t (Carry.sound t ready60) (Carry.sound t ready61)) (Carry.join t (Carry.sound t ready62) (Carry.sound t ready63)))))))
theorem equal_binary_upper :
    ∃ g : ℝ, Tendsto (fun n : ℕ => Saturation.expected 2 n n / n) atTop (𝓝 g) ∧
      g < (3267:ℝ)/4000 :=
  t.final initial allRows
#print axioms equal_binary_upper
end C31.J8
