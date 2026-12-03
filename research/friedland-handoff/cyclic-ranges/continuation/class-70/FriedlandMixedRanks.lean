import FriedlandMixedRank00
import FriedlandMixedRank01
import FriedlandMixedRank02
import FriedlandMixedRank03
import FriedlandMixedRank04
import FriedlandMixedRank05
import FriedlandMixedRank06
import FriedlandMixedRank07
import FriedlandMixedRank08
import FriedlandMixedRank09
import FriedlandMixedRank10
import FriedlandMixedRank11
import FriedlandMixedRank12
import FriedlandMixedGlobalRank
import FriedlandPackedDiagonal

/-! Kernel certification of the 193 individual charts and their three coupled relations. -/

namespace FriedlandMixedRanks
open FriedlandMixedRankData FriedlandMixedData FriedlandPackedRows FriedlandBinaryRows
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

private theorem witness (t : Fin 193) : Certificate 240 240 241 (localRow t.val) := by
  fin_cases t
  · exact chart0
  · exact chart1
  · exact chart2
  · exact chart3
  · exact chart4
  · exact chart5
  · exact chart6
  · exact chart7
  · exact chart8
  · exact chart9
  · exact chart10
  · exact chart11
  · exact chart12
  · exact chart13
  · exact chart14
  · exact chart15
  · exact chart16
  · exact chart17
  · exact chart18
  · exact chart19
  · exact chart20
  · exact chart21
  · exact chart22
  · exact chart23
  · exact chart24
  · exact chart25
  · exact chart26
  · exact chart27
  · exact chart28
  · exact chart29
  · exact chart30
  · exact chart31
  · exact chart32
  · exact chart33
  · exact chart34
  · exact chart35
  · exact chart36
  · exact chart37
  · exact chart38
  · exact chart39
  · exact chart40
  · exact chart41
  · exact chart42
  · exact chart43
  · exact chart44
  · exact chart45
  · exact chart46
  · exact chart47
  · exact chart48
  · exact chart49
  · exact chart50
  · exact chart51
  · exact chart52
  · exact chart53
  · exact chart54
  · exact chart55
  · exact chart56
  · exact chart57
  · exact chart58
  · exact chart59
  · exact chart60
  · exact chart61
  · exact chart62
  · exact chart63
  · exact chart64
  · exact chart65
  · exact chart66
  · exact chart67
  · exact chart68
  · exact chart69
  · exact chart70
  · exact chart71
  · exact chart72
  · exact chart73
  · exact chart74
  · exact chart75
  · exact chart76
  · exact chart77
  · exact chart78
  · exact chart79
  · exact chart80
  · exact chart81
  · exact chart82
  · exact chart83
  · exact chart84
  · exact chart85
  · exact chart86
  · exact chart87
  · exact chart88
  · exact chart89
  · exact chart90
  · exact chart91
  · exact chart92
  · exact chart93
  · exact chart94
  · exact chart95
  · exact chart96
  · exact chart97
  · exact chart98
  · exact chart99
  · exact chart100
  · exact chart101
  · exact chart102
  · exact chart103
  · exact chart104
  · exact chart105
  · exact chart106
  · exact chart107
  · exact chart108
  · exact chart109
  · exact chart110
  · exact chart111
  · exact chart112
  · exact chart113
  · exact chart114
  · exact chart115
  · exact chart116
  · exact chart117
  · exact chart118
  · exact chart119
  · exact chart120
  · exact chart121
  · exact chart122
  · exact chart123
  · exact chart124
  · exact chart125
  · exact chart126
  · exact chart127
  · exact chart128
  · exact chart129
  · exact chart130
  · exact chart131
  · exact chart132
  · exact chart133
  · exact chart134
  · exact chart135
  · exact chart136
  · exact chart137
  · exact chart138
  · exact chart139
  · exact chart140
  · exact chart141
  · exact chart142
  · exact chart143
  · exact chart144
  · exact chart145
  · exact chart146
  · exact chart147
  · exact chart148
  · exact chart149
  · exact chart150
  · exact chart151
  · exact chart152
  · exact chart153
  · exact chart154
  · exact chart155
  · exact chart156
  · exact chart157
  · exact chart158
  · exact chart159
  · exact chart160
  · exact chart161
  · exact chart162
  · exact chart163
  · exact chart164
  · exact chart165
  · exact chart166
  · exact chart167
  · exact chart168
  · exact chart169
  · exact chart170
  · exact chart171
  · exact chart172
  · exact chart173
  · exact chart174
  · exact chart175
  · exact chart176
  · exact chart177
  · exact chart178
  · exact chart179
  · exact chart180
  · exact chart181
  · exact chart182
  · exact chart183
  · exact chart184
  · exact chart185
  · exact chart186
  · exact chart187
  · exact chart188
  · exact chart189
  · exact chart190
  · exact chart191
  · exact chart192

theorem localKernel (t : Fin 193) (v : Fin 240 → ZMod 2)
    (van : ∀ i : Fin 241, (∑ j : Fin 240, bit (localRow t.val i.val) j.val * v j) = 0) : v = 0 := by
  obtain ⟨bound, f, mask, equality⟩ := witness t
  exact kernel_of_diagonal (localRow t.val) f (by decide) bound mask equality v van

theorem globalKernel (v : Fin 746 → ZMod 2)
    (van : ∀ i : Fin 750, (∑ j : Fin 746, bit (globalRow i.val) j.val * v j) = 0) : v = 0 := by
  obtain ⟨bound, f, mask, equality⟩ := globalCertificate
  exact kernel_of_diagonal globalRow f (by decide) bound mask equality v van

end FriedlandMixedRanks

#print axioms FriedlandMixedRanks.localKernel
#print axioms FriedlandMixedRanks.globalKernel
