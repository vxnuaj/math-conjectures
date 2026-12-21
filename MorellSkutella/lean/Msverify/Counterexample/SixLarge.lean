/- Finite-domain elimination on the large section. -/
import Msverify.Counterexample.SixLoads
import Msverify.Counterexample.SevenBound

namespace Msverify.Six.Large
open Seven (leftStep midStep rightStep divide clash)

structure Rules (z : Arc → ℕ) : Prop where
  inRange : ∀ i, z i ∈ allowed ∧ z i ≤ ref i + 539 ∧ ref i ≤ z i + 539
  pin0 : z 0 = 539
  pin1 : z 1 = 539
  pin2 : z 2 = 539
  pin3 : z 3 = 478
  e0 : z 9 = z 0 + z 8
  e1 : z 1 = z 7 + z 6
  e2 : z 2 = z 11 + z 10
  e3 : z 3 = z 5 + z 4
  e4 : z 14 = z 4 + z 13
  e5 : z 8 = z 5 + z 7
  e6 : z 17 = z 6 + z 16
  e7 : z 18 = z 9 + z 15
  e8 : z 10 = z 13 + z 12
  e9 : z 21 = z 11 + z 20
  e10 : z 29 = z 12 + z 28
  e11 : z 14 = z 16 + z 15
  e12 : z 17 = z 25 + z 24
  e13 : z 18 = z 20 + z 19
  e14 : z 19 = z 37 + z 36
  e15 : z 21 = z 23 + z 22
  e16 : z 26 = z 22 + z 25
  e17 : z 33 = z 23 + z 32
  e18 : z 38 = z 24 + z 37
  e19 : z 26 = z 28 + z 27
  e20 : z 27 = z 31 + z 30
  e21 : z 32 = z 29 + z 31
  e22 : z 41 = z 30 + z 40
  e23 : z 33 = z 35 + z 34
  e24 : z 34 = z 43 + z 42
  e25 : z 57 = z 35 + z 56
  e26 : z 36 = z 49 + z 48
  e27 : z 38 = z 40 + z 39
  e28 : z 44 = z 39 + z 43
  e29 : z 53 = z 41 + z 52
  e30 : z 42 = z 46 + z 45
  e31 : z 47 = z 44 + z 46
  e32 : z 50 = z 47 + z 49
  e33 : z 54 = z 48 + z 53
  e34 : z 50 = z 52 + z 51
  e35 : z 51 = z 56 + z 55
  e36 : z 54 = z 63 + z 62
  e37 : z 55 = z 59 + z 58
  e38 : z 57 = z 61 + z 60
  e39 : z 58 = z 75 + z 74
  e40 : z 67 = z 59 + z 66
  e41 : z 64 = z 60 + z 63
  e42 : z 71 = z 61 + z 70
  e43 : z 76 = z 62 + z 75
  e44 : z 64 = z 66 + z 65
  e45 : z 65 = z 69 + z 68
  e46 : z 70 = z 67 + z 69
  e47 : z 79 = z 68 + z 78
  e48 : z 71 = z 73 + z 72
  e49 : z 72 = z 81 + z 80
  e50 : z 95 = z 73 + z 94
  e51 : z 74 = z 87 + z 86
  e52 : z 76 = z 78 + z 77
  e53 : z 82 = z 77 + z 81
  e54 : z 91 = z 79 + z 90
  e55 : z 80 = z 84 + z 83
  e56 : z 85 = z 82 + z 84
  e57 : z 88 = z 85 + z 87
  e58 : z 92 = z 86 + z 91
  e59 : z 88 = z 90 + z 89
  e60 : z 89 = z 94 + z 93
  e61 : z 92 = z 101 + z 100
  e62 : z 93 = z 97 + z 96
  e63 : z 95 = z 99 + z 98
  e64 : z 96 = z 113 + z 112
  e65 : z 105 = z 97 + z 104
  e66 : z 102 = z 98 + z 101
  e67 : z 109 = z 99 + z 108
  e68 : z 114 = z 100 + z 113
  e69 : z 102 = z 104 + z 103
  e70 : z 103 = z 107 + z 106
  e71 : z 108 = z 105 + z 107
  e72 : z 117 = z 106 + z 116
  e73 : z 109 = z 111 + z 110
  e74 : z 110 = z 119 + z 118
  e75 : z 133 = z 111 + z 132
  e76 : z 112 = z 125 + z 124
  e77 : z 114 = z 116 + z 115
  e78 : z 120 = z 115 + z 119
  e79 : z 129 = z 117 + z 128
  e80 : z 118 = z 122 + z 121
  e81 : z 123 = z 120 + z 122
  e82 : z 126 = z 123 + z 125
  e83 : z 130 = z 124 + z 129
  e84 : z 126 = z 128 + z 127
  e85 : z 127 = z 132 + z 131
  e86 : z 130 = z 139 + z 138
  e87 : z 131 = z 135 + z 134
  e88 : z 133 = z 137 + z 136
  e89 : z 134 = z 151 + z 150
  e90 : z 143 = z 135 + z 142
  e91 : z 140 = z 136 + z 139
  e92 : z 147 = z 137 + z 146
  e93 : z 152 = z 138 + z 151
  e94 : z 140 = z 142 + z 141
  e95 : z 141 = z 145 + z 144
  e96 : z 146 = z 143 + z 145
  e97 : z 155 = z 144 + z 154
  e98 : z 147 = z 149 + z 148
  e99 : z 148 = z 157 + z 156
  e100 : z 171 = z 149 + z 170
  e101 : z 150 = z 163 + z 162
  e102 : z 152 = z 154 + z 153
  e103 : z 158 = z 153 + z 157
  e104 : z 167 = z 155 + z 166
  e105 : z 156 = z 160 + z 159
  e106 : z 161 = z 158 + z 160
  e107 : z 164 = z 161 + z 163
  e108 : z 168 = z 162 + z 167
  e109 : z 164 = z 166 + z 165
  e110 : z 165 = z 170 + z 169
  e111 : z 168 = z 177 + z 176
  e112 : z 169 = z 173 + z 172
  e113 : z 171 = z 175 + z 174
  e114 : z 172 = z 189 + z 188
  e115 : z 181 = z 173 + z 180
  e116 : z 178 = z 174 + z 177
  e117 : z 185 = z 175 + z 184
  e118 : z 190 = z 176 + z 189
  e119 : z 178 = z 180 + z 179
  e120 : z 179 = z 183 + z 182
  e121 : z 184 = z 181 + z 183
  e122 : z 193 = z 182 + z 192
  e123 : z 185 = z 187 + z 186
  e124 : z 186 = z 195 + z 194
  e125 : z 209 = z 187 + z 208
  e126 : z 188 = z 201 + z 200
  e127 : z 190 = z 192 + z 191
  e128 : z 196 = z 191 + z 195
  e129 : z 205 = z 193 + z 204
  e130 : z 194 = z 198 + z 197
  e131 : z 199 = z 196 + z 198
  e132 : z 202 = z 199 + z 201
  e133 : z 206 = z 200 + z 205
  e134 : z 202 = z 204 + z 203
  e135 : z 203 = z 208 + z 207
  e136 : z 206 = z 213 + z 212
  e137 : z 207 = z 211 + z 210
  e138 : z 209 = z 215 + z 214
  e139 : z 210 = z 219 + z 218
  e140 : z 225 = z 211 + z 224
  e141 : z 216 = z 212 + z 215
  e142 : z 220 = z 213 + z 219
  e143 : z 224 = z 214 + z 223
  e144 : z 216 = z 217 + 0
  e145 : z 217 = z 222 + z 221
  e146 : z 226 = z 218 + z 225
  e147 : z 223 = z 220 + z 222

theorem admit {x a : ℕ} {T : List ℕ}
    (h : a ∈ allowed ∧ a ≤ x + 539 ∧ x ≤ a + 539)
    (w : ∀ i ∈ allowed, i ≤ x + 539 → x ≤ i + 539 → i ∈ T) : a ∈ T :=
  w a h.1 h.2.1 h.2.2

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

theorem contradiction (z : Arc → ℕ) (r : Rules z) : False := by
  have h0 : z 0 ∈ [539] := by simp [r.pin0]
  have h1 : z 1 ∈ [539] := by simp [r.pin1]
  have h2 : z 2 ∈ [539] := by simp [r.pin2]
  have h3 : z 3 ∈ [478] := by simp [r.pin3]
  have h4 : z 4 ∈ [0,405,478,539,883,944] := admit (r.inRange 4) (by decide +kernel)
  have h5 : z 5 ∈ [0,405,478,539] := admit (r.inRange 5) (by decide +kernel)
  have h6 : z 6 ∈ [0,405,478,539] := admit (r.inRange 6) (by decide +kernel)
  have h7 : z 7 ∈ [0,405,478,539,883,944] := admit (r.inRange 7) (by decide +kernel)
  have h8 : z 8 ∈ [405,478,539,883,944,1017,1078] := admit (r.inRange 8) (by decide +kernel)
  have h9 : z 9 ∈ [478,539,883,944,1017,1078,1422,1483] := admit (r.inRange 9) (by decide +kernel)
  have h10 : z 10 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 10) (by decide +kernel)
  have h11 : z 11 ∈ [0,405,478,539] := admit (r.inRange 11) (by decide +kernel)
  have h12 : z 12 ∈ [0,405,478,539,883] := admit (r.inRange 12) (by decide +kernel)
  have h13 : z 13 ∈ [0,405,478,539] := admit (r.inRange 13) (by decide +kernel)
  have h14 : z 14 ∈ [405,478,539,883,944,1017,1078] := admit (r.inRange 14) (by decide +kernel)
  have h15 : z 15 ∈ [0,405,478,539] := admit (r.inRange 15) (by decide +kernel)
  have h16 : z 16 ∈ [0,405,478,539,883,944] := admit (r.inRange 16) (by decide +kernel)
  have h17 : z 17 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 17) (by decide +kernel)
  have h18 : z 18 ∈ [478,539,883,944,1017,1078,1422,1483] := admit (r.inRange 18) (by decide +kernel)
  have h19 : z 19 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 19) (by decide +kernel)
  have h20 : z 20 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 20) (by decide +kernel)
  have h21 : z 21 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 21) (by decide +kernel)
  have h22 : z 22 ∈ [0,405,478,539] := admit (r.inRange 22) (by decide +kernel)
  have h23 : z 23 ∈ [0,405,478,539,883,944] := admit (r.inRange 23) (by decide +kernel)
  have h24 : z 24 ∈ [0,405,478,539] := admit (r.inRange 24) (by decide +kernel)
  have h25 : z 25 ∈ [0,405,478,539,883,944] := admit (r.inRange 25) (by decide +kernel)
  have h26 : z 26 ∈ [405,478,539,883,944,1017,1078] := admit (r.inRange 26) (by decide +kernel)
  have h27 : z 27 ∈ [0,405,478,539,883,944] := admit (r.inRange 27) (by decide +kernel)
  have h28 : z 28 ∈ [0,405,478,539] := admit (r.inRange 28) (by decide +kernel)
  have h29 : z 29 ∈ [0,405,478,539,883,944] := admit (r.inRange 29) (by decide +kernel)
  have h30 : z 30 ∈ [0,405,478,539,883] := admit (r.inRange 30) (by decide +kernel)
  have h31 : z 31 ∈ [0,405,478,539] := admit (r.inRange 31) (by decide +kernel)
  have h32 : z 32 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 32) (by decide +kernel)
  have h33 : z 33 ∈ [478,539,883,944,1017,1078,1422,1483] := admit (r.inRange 33) (by decide +kernel)
  have h34 : z 34 ∈ [405,478,539,883,944,1017,1078] := admit (r.inRange 34) (by decide +kernel)
  have h35 : z 35 ∈ [0,405,478,539,883] := admit (r.inRange 35) (by decide +kernel)
  have h36 : z 36 ∈ [0,405,478,539] := admit (r.inRange 36) (by decide +kernel)
  have h37 : z 37 ∈ [0,405,478,539,883,944] := admit (r.inRange 37) (by decide +kernel)
  have h38 : z 38 ∈ [405,478,539,883,944,1017,1078] := admit (r.inRange 38) (by decide +kernel)
  have h39 : z 39 ∈ [0,405,478,539,883,944] := admit (r.inRange 39) (by decide +kernel)
  have h40 : z 40 ∈ [0,405,478,539] := admit (r.inRange 40) (by decide +kernel)
  have h41 : z 41 ∈ [0,405,478,539,883,944] := admit (r.inRange 41) (by decide +kernel)
  have h42 : z 42 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 42) (by decide +kernel)
  have h43 : z 43 ∈ [0,405,478,539] := admit (r.inRange 43) (by decide +kernel)
  have h44 : z 44 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 44) (by decide +kernel)
  have h45 : z 45 ∈ [0,405,478,539] := admit (r.inRange 45) (by decide +kernel)
  have h46 : z 46 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 46) (by decide +kernel)
  have h47 : z 47 ∈ [539,883,944,1017,1078,1422,1483,1556] := admit (r.inRange 47) (by decide +kernel)
  have h48 : z 48 ∈ [0,405,478,539] := admit (r.inRange 48) (by decide +kernel)
  have h49 : z 49 ∈ [0,405,478,539] := admit (r.inRange 49) (by decide +kernel)
  have h50 : z 50 ∈ [883,944,1017,1078,1422,1483,1556,1617] := admit (r.inRange 50) (by decide +kernel)
  have h51 : z 51 ∈ [478,539,883,944,1017,1078,1422,1483] := admit (r.inRange 51) (by decide +kernel)
  have h52 : z 52 ∈ [0,405,478,539] := admit (r.inRange 52) (by decide +kernel)
  have h53 : z 53 ∈ [0,405,478,539,883,944] := admit (r.inRange 53) (by decide +kernel)
  have h54 : z 54 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 54) (by decide +kernel)
  have h55 : z 55 ∈ [405,478,539,883,944,1017,1078] := admit (r.inRange 55) (by decide +kernel)
  have h56 : z 56 ∈ [0,405,478,539] := admit (r.inRange 56) (by decide +kernel)
  have h57 : z 57 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 57) (by decide +kernel)
  have h58 : z 58 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 58) (by decide +kernel)
  have h59 : z 59 ∈ [0,405,478,539] := admit (r.inRange 59) (by decide +kernel)
  have h60 : z 60 ∈ [0,405,478,539] := admit (r.inRange 60) (by decide +kernel)
  have h61 : z 61 ∈ [0,405,478,539,883,944] := admit (r.inRange 61) (by decide +kernel)
  have h62 : z 62 ∈ [0,405,478,539] := admit (r.inRange 62) (by decide +kernel)
  have h63 : z 63 ∈ [0,405,478,539,883,944] := admit (r.inRange 63) (by decide +kernel)
  have h64 : z 64 ∈ [405,478,539,883,944,1017,1078] := admit (r.inRange 64) (by decide +kernel)
  have h65 : z 65 ∈ [0,405,478,539,883,944] := admit (r.inRange 65) (by decide +kernel)
  have h66 : z 66 ∈ [0,405,478,539] := admit (r.inRange 66) (by decide +kernel)
  have h67 : z 67 ∈ [0,405,478,539,883] := admit (r.inRange 67) (by decide +kernel)
  have h68 : z 68 ∈ [0,405,478,539] := admit (r.inRange 68) (by decide +kernel)
  have h69 : z 69 ∈ [0,405,478,539] := admit (r.inRange 69) (by decide +kernel)
  have h70 : z 70 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 70) (by decide +kernel)
  have h71 : z 71 ∈ [478,539,883,944,1017,1078,1422,1483] := admit (r.inRange 71) (by decide +kernel)
  have h72 : z 72 ∈ [405,478,539,883,944,1017,1078] := admit (r.inRange 72) (by decide +kernel)
  have h73 : z 73 ∈ [0,405,478,539,883] := admit (r.inRange 73) (by decide +kernel)
  have h74 : z 74 ∈ [0,405,478,539] := admit (r.inRange 74) (by decide +kernel)
  have h75 : z 75 ∈ [0,405,478,539,883,944] := admit (r.inRange 75) (by decide +kernel)
  have h76 : z 76 ∈ [405,478,539,883,944,1017,1078] := admit (r.inRange 76) (by decide +kernel)
  have h77 : z 77 ∈ [0,405,478,539,883,944] := admit (r.inRange 77) (by decide +kernel)
  have h78 : z 78 ∈ [0,405,478,539] := admit (r.inRange 78) (by decide +kernel)
  have h79 : z 79 ∈ [0,405,478,539,883] := admit (r.inRange 79) (by decide +kernel)
  have h80 : z 80 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 80) (by decide +kernel)
  have h81 : z 81 ∈ [0,405,478,539] := admit (r.inRange 81) (by decide +kernel)
  have h82 : z 82 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 82) (by decide +kernel)
  have h83 : z 83 ∈ [0,405,478,539] := admit (r.inRange 83) (by decide +kernel)
  have h84 : z 84 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 84) (by decide +kernel)
  have h85 : z 85 ∈ [539,883,944,1017,1078,1422,1483,1556] := admit (r.inRange 85) (by decide +kernel)
  have h86 : z 86 ∈ [0,405,478,539] := admit (r.inRange 86) (by decide +kernel)
  have h87 : z 87 ∈ [0,405,478,539] := admit (r.inRange 87) (by decide +kernel)
  have h88 : z 88 ∈ [883,944,1017,1078,1422,1483,1556,1617] := admit (r.inRange 88) (by decide +kernel)
  have h89 : z 89 ∈ [478,539,883,944,1017,1078,1422,1483] := admit (r.inRange 89) (by decide +kernel)
  have h90 : z 90 ∈ [0,405,478,539] := admit (r.inRange 90) (by decide +kernel)
  have h91 : z 91 ∈ [0,405,478,539,883,944] := admit (r.inRange 91) (by decide +kernel)
  have h92 : z 92 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 92) (by decide +kernel)
  have h93 : z 93 ∈ [405,478,539,883,944,1017,1078] := admit (r.inRange 93) (by decide +kernel)
  have h94 : z 94 ∈ [0,405,478,539] := admit (r.inRange 94) (by decide +kernel)
  have h95 : z 95 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 95) (by decide +kernel)
  have h96 : z 96 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 96) (by decide +kernel)
  have h97 : z 97 ∈ [0,405,478,539] := admit (r.inRange 97) (by decide +kernel)
  have h98 : z 98 ∈ [0,405,478,539] := admit (r.inRange 98) (by decide +kernel)
  have h99 : z 99 ∈ [0,405,478,539,883,944] := admit (r.inRange 99) (by decide +kernel)
  have h100 : z 100 ∈ [0,405,478,539] := admit (r.inRange 100) (by decide +kernel)
  have h101 : z 101 ∈ [0,405,478,539,883,944] := admit (r.inRange 101) (by decide +kernel)
  have h102 : z 102 ∈ [405,478,539,883,944,1017,1078] := admit (r.inRange 102) (by decide +kernel)
  have h103 : z 103 ∈ [0,405,478,539,883,944] := admit (r.inRange 103) (by decide +kernel)
  have h104 : z 104 ∈ [0,405,478,539] := admit (r.inRange 104) (by decide +kernel)
  have h105 : z 105 ∈ [0,405,478,539] := admit (r.inRange 105) (by decide +kernel)
  have h106 : z 106 ∈ [0,405,478,539] := admit (r.inRange 106) (by decide +kernel)
  have h107 : z 107 ∈ [0,405,478,539] := admit (r.inRange 107) (by decide +kernel)
  have h108 : z 108 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 108) (by decide +kernel)
  have h109 : z 109 ∈ [478,539,883,944,1017,1078,1422,1483] := admit (r.inRange 109) (by decide +kernel)
  have h110 : z 110 ∈ [405,478,539,883,944,1017,1078] := admit (r.inRange 110) (by decide +kernel)
  have h111 : z 111 ∈ [0,405,478,539,883] := admit (r.inRange 111) (by decide +kernel)
  have h112 : z 112 ∈ [0,405,478,539] := admit (r.inRange 112) (by decide +kernel)
  have h113 : z 113 ∈ [0,405,478,539,883,944] := admit (r.inRange 113) (by decide +kernel)
  have h114 : z 114 ∈ [405,478,539,883,944,1017,1078] := admit (r.inRange 114) (by decide +kernel)
  have h115 : z 115 ∈ [0,405,478,539,883,944] := admit (r.inRange 115) (by decide +kernel)
  have h116 : z 116 ∈ [0,405,478,539] := admit (r.inRange 116) (by decide +kernel)
  have h117 : z 117 ∈ [0,405,478,539] := admit (r.inRange 117) (by decide +kernel)
  have h118 : z 118 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 118) (by decide +kernel)
  have h119 : z 119 ∈ [0,405,478,539] := admit (r.inRange 119) (by decide +kernel)
  have h120 : z 120 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 120) (by decide +kernel)
  have h121 : z 121 ∈ [0,405,478,539] := admit (r.inRange 121) (by decide +kernel)
  have h122 : z 122 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 122) (by decide +kernel)
  have h123 : z 123 ∈ [539,883,944,1017,1078,1422,1483,1556] := admit (r.inRange 123) (by decide +kernel)
  have h124 : z 124 ∈ [0,405,478,539] := admit (r.inRange 124) (by decide +kernel)
  have h125 : z 125 ∈ [0,405,478,539] := admit (r.inRange 125) (by decide +kernel)
  have h126 : z 126 ∈ [883,944,1017,1078,1422,1483,1556,1617] := admit (r.inRange 126) (by decide +kernel)
  have h127 : z 127 ∈ [405,478,539,883,944,1017,1078,1422] := admit (r.inRange 127) (by decide +kernel)
  have h128 : z 128 ∈ [0,405,478,539] := admit (r.inRange 128) (by decide +kernel)
  have h129 : z 129 ∈ [0,405,478,539,883,944] := admit (r.inRange 129) (by decide +kernel)
  have h130 : z 130 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 130) (by decide +kernel)
  have h131 : z 131 ∈ [405,478,539,883,944,1017,1078] := admit (r.inRange 131) (by decide +kernel)
  have h132 : z 132 ∈ [0,405,478,539] := admit (r.inRange 132) (by decide +kernel)
  have h133 : z 133 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 133) (by decide +kernel)
  have h134 : z 134 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 134) (by decide +kernel)
  have h135 : z 135 ∈ [0,405,478,539] := admit (r.inRange 135) (by decide +kernel)
  have h136 : z 136 ∈ [0,405,478,539] := admit (r.inRange 136) (by decide +kernel)
  have h137 : z 137 ∈ [0,405,478,539,883,944] := admit (r.inRange 137) (by decide +kernel)
  have h138 : z 138 ∈ [0,405,478,539] := admit (r.inRange 138) (by decide +kernel)
  have h139 : z 139 ∈ [0,405,478,539,883,944] := admit (r.inRange 139) (by decide +kernel)
  have h140 : z 140 ∈ [405,478,539,883,944,1017,1078] := admit (r.inRange 140) (by decide +kernel)
  have h141 : z 141 ∈ [0,405,478,539,883,944] := admit (r.inRange 141) (by decide +kernel)
  have h142 : z 142 ∈ [0,405,478,539] := admit (r.inRange 142) (by decide +kernel)
  have h143 : z 143 ∈ [0,405,478,539] := admit (r.inRange 143) (by decide +kernel)
  have h144 : z 144 ∈ [0,405,478,539] := admit (r.inRange 144) (by decide +kernel)
  have h145 : z 145 ∈ [0,405,478,539] := admit (r.inRange 145) (by decide +kernel)
  have h146 : z 146 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 146) (by decide +kernel)
  have h147 : z 147 ∈ [478,539,883,944,1017,1078,1422,1483] := admit (r.inRange 147) (by decide +kernel)
  have h148 : z 148 ∈ [405,478,539,883,944,1017,1078] := admit (r.inRange 148) (by decide +kernel)
  have h149 : z 149 ∈ [0,405,478,539,883] := admit (r.inRange 149) (by decide +kernel)
  have h150 : z 150 ∈ [0,405,478,539] := admit (r.inRange 150) (by decide +kernel)
  have h151 : z 151 ∈ [0,405,478,539,883,944] := admit (r.inRange 151) (by decide +kernel)
  have h152 : z 152 ∈ [405,478,539,883,944,1017,1078] := admit (r.inRange 152) (by decide +kernel)
  have h153 : z 153 ∈ [0,405,478,539,883,944] := admit (r.inRange 153) (by decide +kernel)
  have h154 : z 154 ∈ [0,405,478,539] := admit (r.inRange 154) (by decide +kernel)
  have h155 : z 155 ∈ [0,405,478,539] := admit (r.inRange 155) (by decide +kernel)
  have h156 : z 156 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 156) (by decide +kernel)
  have h157 : z 157 ∈ [0,405,478,539] := admit (r.inRange 157) (by decide +kernel)
  have h158 : z 158 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 158) (by decide +kernel)
  have h159 : z 159 ∈ [0,405,478,539] := admit (r.inRange 159) (by decide +kernel)
  have h160 : z 160 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 160) (by decide +kernel)
  have h161 : z 161 ∈ [539,883,944,1017,1078,1422,1483,1556] := admit (r.inRange 161) (by decide +kernel)
  have h162 : z 162 ∈ [0,405,478,539] := admit (r.inRange 162) (by decide +kernel)
  have h163 : z 163 ∈ [0,405,478,539] := admit (r.inRange 163) (by decide +kernel)
  have h164 : z 164 ∈ [883,944,1017,1078,1422,1483,1556,1617] := admit (r.inRange 164) (by decide +kernel)
  have h165 : z 165 ∈ [405,478,539,883,944,1017,1078] := admit (r.inRange 165) (by decide +kernel)
  have h166 : z 166 ∈ [0,405,478,539] := admit (r.inRange 166) (by decide +kernel)
  have h167 : z 167 ∈ [0,405,478,539,883,944] := admit (r.inRange 167) (by decide +kernel)
  have h168 : z 168 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 168) (by decide +kernel)
  have h169 : z 169 ∈ [405,478,539,883,944,1017,1078] := admit (r.inRange 169) (by decide +kernel)
  have h170 : z 170 ∈ [0,405,478,539] := admit (r.inRange 170) (by decide +kernel)
  have h171 : z 171 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 171) (by decide +kernel)
  have h172 : z 172 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 172) (by decide +kernel)
  have h173 : z 173 ∈ [0,405,478,539] := admit (r.inRange 173) (by decide +kernel)
  have h174 : z 174 ∈ [0,405,478,539] := admit (r.inRange 174) (by decide +kernel)
  have h175 : z 175 ∈ [0,405,478,539,883,944] := admit (r.inRange 175) (by decide +kernel)
  have h176 : z 176 ∈ [0,405,478,539] := admit (r.inRange 176) (by decide +kernel)
  have h177 : z 177 ∈ [0,405,478,539,883,944] := admit (r.inRange 177) (by decide +kernel)
  have h178 : z 178 ∈ [405,478,539,883,944,1017,1078] := admit (r.inRange 178) (by decide +kernel)
  have h179 : z 179 ∈ [0,405,478,539,883,944] := admit (r.inRange 179) (by decide +kernel)
  have h180 : z 180 ∈ [0,405,478,539] := admit (r.inRange 180) (by decide +kernel)
  have h181 : z 181 ∈ [0,405,478,539] := admit (r.inRange 181) (by decide +kernel)
  have h182 : z 182 ∈ [0,405,478,539] := admit (r.inRange 182) (by decide +kernel)
  have h183 : z 183 ∈ [0,405,478,539,883] := admit (r.inRange 183) (by decide +kernel)
  have h184 : z 184 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 184) (by decide +kernel)
  have h185 : z 185 ∈ [478,539,883,944,1017,1078,1422,1483] := admit (r.inRange 185) (by decide +kernel)
  have h186 : z 186 ∈ [405,478,539,883,944,1017,1078] := admit (r.inRange 186) (by decide +kernel)
  have h187 : z 187 ∈ [0,405,478,539,883] := admit (r.inRange 187) (by decide +kernel)
  have h188 : z 188 ∈ [0,405,478,539] := admit (r.inRange 188) (by decide +kernel)
  have h189 : z 189 ∈ [0,405,478,539,883,944] := admit (r.inRange 189) (by decide +kernel)
  have h190 : z 190 ∈ [405,478,539,883,944,1017,1078] := admit (r.inRange 190) (by decide +kernel)
  have h191 : z 191 ∈ [0,405,478,539,883,944] := admit (r.inRange 191) (by decide +kernel)
  have h192 : z 192 ∈ [0,405,478,539] := admit (r.inRange 192) (by decide +kernel)
  have h193 : z 193 ∈ [0,405,478,539] := admit (r.inRange 193) (by decide +kernel)
  have h194 : z 194 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 194) (by decide +kernel)
  have h195 : z 195 ∈ [0,405,478,539] := admit (r.inRange 195) (by decide +kernel)
  have h196 : z 196 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 196) (by decide +kernel)
  have h197 : z 197 ∈ [0,405,478,539] := admit (r.inRange 197) (by decide +kernel)
  have h198 : z 198 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 198) (by decide +kernel)
  have h199 : z 199 ∈ [539,883,944,1017,1078,1422,1483,1556] := admit (r.inRange 199) (by decide +kernel)
  have h200 : z 200 ∈ [0,405,478,539] := admit (r.inRange 200) (by decide +kernel)
  have h201 : z 201 ∈ [0,405,478,539] := admit (r.inRange 201) (by decide +kernel)
  have h202 : z 202 ∈ [883,944,1017,1078,1422,1483,1556,1617] := admit (r.inRange 202) (by decide +kernel)
  have h203 : z 203 ∈ [405,478,539,883,944,1017,1078] := admit (r.inRange 203) (by decide +kernel)
  have h204 : z 204 ∈ [0,405,478,539] := admit (r.inRange 204) (by decide +kernel)
  have h205 : z 205 ∈ [0,405,478,539,883,944] := admit (r.inRange 205) (by decide +kernel)
  have h206 : z 206 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 206) (by decide +kernel)
  have h207 : z 207 ∈ [405,478,539,883,944,1017,1078] := admit (r.inRange 207) (by decide +kernel)
  have h208 : z 208 ∈ [0,405,478,539] := admit (r.inRange 208) (by decide +kernel)
  have h209 : z 209 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 209) (by decide +kernel)
  have h210 : z 210 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 210) (by decide +kernel)
  have h211 : z 211 ∈ [0,405,478,539] := admit (r.inRange 211) (by decide +kernel)
  have h212 : z 212 ∈ [0,405,478,539] := admit (r.inRange 212) (by decide +kernel)
  have h213 : z 213 ∈ [0,405,478,539,883,944] := admit (r.inRange 213) (by decide +kernel)
  have h214 : z 214 ∈ [0,405,478,539] := admit (r.inRange 214) (by decide +kernel)
  have h215 : z 215 ∈ [0,405,478,539,883] := admit (r.inRange 215) (by decide +kernel)
  have h216 : z 216 ∈ [0,405,478,539,883,944] := admit (r.inRange 216) (by decide +kernel)
  have h217 : z 217 ∈ [0,405,478,539,883,944] := admit (r.inRange 217) (by decide +kernel)
  have h218 : z 218 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 218) (by decide +kernel)
  have h219 : z 219 ∈ [0,405,478,539] := admit (r.inRange 219) (by decide +kernel)
  have h220 : z 220 ∈ [0,405,478,539,883,944] := admit (r.inRange 220) (by decide +kernel)
  have h221 : z 221 ∈ [0,405,478,539] := admit (r.inRange 221) (by decide +kernel)
  have h222 : z 222 ∈ [0,405,478,539,883] := admit (r.inRange 222) (by decide +kernel)
  have h223 : z 223 ∈ [405,478,539,883,944,1017,1078] := admit (r.inRange 223) (by decide +kernel)
  have h224 : z 224 ∈ [539,883,944,1017,1078,1422,1483,1556] := admit (r.inRange 224) (by decide +kernel)
  have h225 : z 225 ∈ [539,883,944,1017,1078,1422,1483,1556] := admit (r.inRange 225) (by decide +kernel)
  have h226 : z 226 ∈ [1017,1078,1422,1483,1556,1617,1961,2022] := admit (r.inRange 226) (by decide +kernel)
  have h227 : 0 ∈ [0] := by simp
  have h9 : z 9 ∈ [944,1017,1078,1422,1483] := leftStep r.e0 h9 h0 h8 (by decide +kernel)
  have h8 : z 8 ∈ [405,478,539,883,944] := rightStep r.e0 h9 h0 h8 (by decide +kernel)
  have h7 : z 7 ∈ [0,539] := midStep r.e1 h1 h7 h6 (by decide +kernel)
  have h6 : z 6 ∈ [0,539] := rightStep r.e1 h1 h7 h6 (by decide +kernel)
  have h11 : z 11 ∈ [0,539] := midStep r.e2 h2 h11 h10 (by decide +kernel)
  have h10 : z 10 ∈ [0,539] := rightStep r.e2 h2 h11 h10 (by decide +kernel)
  have h5 : z 5 ∈ [0,478] := midStep r.e3 h3 h5 h4 (by decide +kernel)
  have h4 : z 4 ∈ [0,478] := rightStep r.e3 h3 h5 h4 (by decide +kernel)
  have h14 : z 14 ∈ [405,478,539,883,1017] := leftStep r.e4 h14 h4 h13 (by decide +kernel)
  have h8 : z 8 ∈ [478,539] := leftStep r.e5 h8 h5 h7 (by decide +kernel)
  have h18 : z 18 ∈ [944,1017,1078,1422,1483] := leftStep r.e7 h18 h9 h15 (by decide +kernel)
  have h13 : z 13 ∈ [0,539] := midStep r.e8 h10 h13 h12 (by decide +kernel)
  have h12 : z 12 ∈ [0,539] := rightStep r.e8 h10 h13 h12 (by decide +kernel)
  have h29 : z 29 ∈ [0,405,478,539,944] := leftStep r.e10 h29 h12 h28 (by decide +kernel)
  have h16 : z 16 ∈ [0,405,478,539,883] := midStep r.e11 h14 h16 h15 (by decide +kernel)
  have h9 : z 9 ∈ [1017,1078] := leftStep r.e0 h9 h0 h8 (by decide +kernel)
  have h14 : z 14 ∈ [478,539,1017] := leftStep r.e4 h14 h4 h13 (by decide +kernel)
  have h18 : z 18 ∈ [1017,1078,1422,1483] := leftStep r.e7 h18 h9 h15 (by decide +kernel)
  have h15 : z 15 ∈ [0,405] := rightStep r.e7 h18 h9 h15 (by decide +kernel)
  have h14 : z 14 ∈ [478,539] := leftStep r.e11 h14 h16 h15 (by decide +kernel)
  have h16 : z 16 ∈ [478,539] := midStep r.e11 h14 h16 h15 (by decide +kernel)
  have h15 : z 15 ∈ [0] := rightStep r.e11 h14 h16 h15 (by decide +kernel)
  have h17 : z 17 ∈ [478,539,1017] := leftStep r.e6 h17 h6 h16 (by decide +kernel)
  have h18 : z 18 ∈ [1017,1078] := leftStep r.e7 h18 h9 h15 (by decide +kernel)
  have h25 : z 25 ∈ [0,478,539] := midStep r.e12 h17 h25 h24 (by decide +kernel)
  have h24 : z 24 ∈ [0,478,539] := rightStep r.e12 h17 h25 h24 (by decide +kernel)
  have h20 : z 20 ∈ [0,478,539,1017] := midStep r.e13 h18 h20 h19 (by decide +kernel)
  have h19 : z 19 ∈ [0,478,539,1017] := rightStep r.e13 h18 h20 h19 (by decide +kernel)
  have h37 : z 37 ∈ [0,478,539] := midStep r.e14 h19 h37 h36 (by decide +kernel)
  have h36 : z 36 ∈ [0,478,539] := rightStep r.e14 h19 h37 h36 (by decide +kernel)
  have h38 : z 38 ∈ [478,539,1017,1078] := leftStep r.e18 h38 h24 h37 (by decide +kernel)
  have h49 : z 49 ∈ [0,478,539] := midStep r.e26 h36 h49 h48 (by decide +kernel)
  have h48 : z 48 ∈ [0,478,539] := rightStep r.e26 h36 h49 h48 (by decide +kernel)
  have h40 : z 40 ∈ [0,478,539] := midStep r.e27 h38 h40 h39 (by decide +kernel)
  have h39 : z 39 ∈ [0,478,539] := rightStep r.e27 h38 h40 h39 (by decide +kernel)
  have h21 : z 21 ∈ [0,478,539,1017] := leftStep r.e9 h21 h11 h20 (by decide +kernel)
  have h23 : z 23 ∈ [0,478,539] := midStep r.e15 h21 h23 h22 (by decide +kernel)
  have h22 : z 22 ∈ [0,478,539] := rightStep r.e15 h21 h23 h22 (by decide +kernel)
  have h26 : z 26 ∈ [478,539,1017,1078] := leftStep r.e16 h26 h22 h25 (by decide +kernel)
  have h28 : z 28 ∈ [0,478,539] := midStep r.e19 h26 h28 h27 (by decide +kernel)
  have h27 : z 27 ∈ [0,478,539] := rightStep r.e19 h26 h28 h27 (by decide +kernel)
  have h31 : z 31 ∈ [0,478,539] := midStep r.e20 h27 h31 h30 (by decide +kernel)
  have h30 : z 30 ∈ [0,478,539] := rightStep r.e20 h27 h31 h30 (by decide +kernel)
  have h41 : z 41 ∈ [0,478,539] := leftStep r.e22 h41 h30 h40 (by decide +kernel)
  have h29 : z 29 ∈ [0,478,539] := leftStep r.e10 h29 h12 h28 (by decide +kernel)
  have h32 : z 32 ∈ [0,478,539,1017] := leftStep r.e21 h32 h29 h31 (by decide +kernel)
  have h33 : z 33 ∈ [478,539,1017,1078] := leftStep r.e17 h33 h23 h32 (by decide +kernel)
  have h35 : z 35 ∈ [0,478,539] := midStep r.e23 h33 h35 h34 (by decide +kernel)
  have h34 : z 34 ∈ [478,539,1017,1078] := rightStep r.e23 h33 h35 h34 (by decide +kernel)
  have h43 : z 43 ∈ [0,478,539] := midStep r.e24 h34 h43 h42 (by decide +kernel)
  have h42 : z 42 ∈ [0,478,539,1017] := rightStep r.e24 h34 h43 h42 (by decide +kernel)
  have h44 : z 44 ∈ [0,478,539,1017] := leftStep r.e28 h44 h39 h43 (by decide +kernel)
  have h46 : z 46 ∈ [0,478,539,1017] := midStep r.e30 h42 h46 h45 (by decide +kernel)
  have h45 : z 45 ∈ [0,478,539] := rightStep r.e30 h42 h46 h45 (by decide +kernel)
  have h47 : z 47 ∈ [539,1017,1078,1556] := leftStep r.e31 h47 h44 h46 (by decide +kernel)
  have h50 : z 50 ∈ [1017,1078,1556,1617] := leftStep r.e32 h50 h47 h49 (by decide +kernel)
  have h52 : z 52 ∈ [0,478,539] := midStep r.e34 h50 h52 h51 (by decide +kernel)
  have h51 : z 51 ∈ [478,539,1017,1078] := rightStep r.e34 h50 h52 h51 (by decide +kernel)
  have h56 : z 56 ∈ [0,478,539] := midStep r.e35 h51 h56 h55 (by decide +kernel)
  have h55 : z 55 ∈ [478,539,1017,1078] := rightStep r.e35 h51 h56 h55 (by decide +kernel)
  have h59 : z 59 ∈ [0,478,539] := midStep r.e37 h55 h59 h58 (by decide +kernel)
  have h58 : z 58 ∈ [0,478,539,1017] := rightStep r.e37 h55 h59 h58 (by decide +kernel)
  have h75 : z 75 ∈ [0,478,539] := midStep r.e39 h58 h75 h74 (by decide +kernel)
  have h74 : z 74 ∈ [0,478,539] := rightStep r.e39 h58 h75 h74 (by decide +kernel)
  have h87 : z 87 ∈ [0,478,539] := midStep r.e51 h74 h87 h86 (by decide +kernel)
  have h86 : z 86 ∈ [0,478,539] := rightStep r.e51 h74 h87 h86 (by decide +kernel)
  have h57 : z 57 ∈ [0,478,539,1017] := leftStep r.e25 h57 h35 h56 (by decide +kernel)
  have h53 : z 53 ∈ [0,478,539] := leftStep r.e29 h53 h41 h52 (by decide +kernel)
  have h54 : z 54 ∈ [0,478,539,1017] := leftStep r.e33 h54 h48 h53 (by decide +kernel)
  have h63 : z 63 ∈ [0,478,539] := midStep r.e36 h54 h63 h62 (by decide +kernel)
  have h62 : z 62 ∈ [0,478,539] := rightStep r.e36 h54 h63 h62 (by decide +kernel)
  have h61 : z 61 ∈ [0,478,539] := midStep r.e38 h57 h61 h60 (by decide +kernel)
  have h60 : z 60 ∈ [0,478,539] := rightStep r.e38 h57 h61 h60 (by decide +kernel)
  have h64 : z 64 ∈ [478,539,1017,1078] := leftStep r.e41 h64 h60 h63 (by decide +kernel)
  have h76 : z 76 ∈ [478,539,1017,1078] := leftStep r.e43 h76 h62 h75 (by decide +kernel)
  have h66 : z 66 ∈ [0,478,539] := midStep r.e44 h64 h66 h65 (by decide +kernel)
  have h65 : z 65 ∈ [0,478,539] := rightStep r.e44 h64 h66 h65 (by decide +kernel)
  have h69 : z 69 ∈ [0,478,539] := midStep r.e45 h65 h69 h68 (by decide +kernel)
  have h68 : z 68 ∈ [0,478,539] := rightStep r.e45 h65 h69 h68 (by decide +kernel)
  have h78 : z 78 ∈ [0,478,539] := midStep r.e52 h76 h78 h77 (by decide +kernel)
  have h77 : z 77 ∈ [0,478,539] := rightStep r.e52 h76 h78 h77 (by decide +kernel)
  have h67 : z 67 ∈ [0,478,539] := leftStep r.e40 h67 h59 h66 (by decide +kernel)
  have h70 : z 70 ∈ [0,478,539,1017] := leftStep r.e46 h70 h67 h69 (by decide +kernel)
  have h79 : z 79 ∈ [0,478,539] := leftStep r.e47 h79 h68 h78 (by decide +kernel)
  have h71 : z 71 ∈ [478,539,1017,1078] := leftStep r.e42 h71 h61 h70 (by decide +kernel)
  have h73 : z 73 ∈ [0,478,539] := midStep r.e48 h71 h73 h72 (by decide +kernel)
  have h72 : z 72 ∈ [478,539,1017,1078] := rightStep r.e48 h71 h73 h72 (by decide +kernel)
  have h81 : z 81 ∈ [0,478,539] := midStep r.e49 h72 h81 h80 (by decide +kernel)
  have h80 : z 80 ∈ [0,478,539,1017] := rightStep r.e49 h72 h81 h80 (by decide +kernel)
  have h82 : z 82 ∈ [0,478,539,1017] := leftStep r.e53 h82 h77 h81 (by decide +kernel)
  have h84 : z 84 ∈ [0,478,539,1017] := midStep r.e55 h80 h84 h83 (by decide +kernel)
  have h83 : z 83 ∈ [0,478,539] := rightStep r.e55 h80 h84 h83 (by decide +kernel)
  have h85 : z 85 ∈ [539,1017,1078,1556] := leftStep r.e56 h85 h82 h84 (by decide +kernel)
  have h88 : z 88 ∈ [1017,1078,1556,1617] := leftStep r.e57 h88 h85 h87 (by decide +kernel)
  have h90 : z 90 ∈ [0,478,539] := midStep r.e59 h88 h90 h89 (by decide +kernel)
  have h89 : z 89 ∈ [478,539,1017,1078] := rightStep r.e59 h88 h90 h89 (by decide +kernel)
  have h94 : z 94 ∈ [0,478,539] := midStep r.e60 h89 h94 h93 (by decide +kernel)
  have h93 : z 93 ∈ [478,539,1017,1078] := rightStep r.e60 h89 h94 h93 (by decide +kernel)
  have h97 : z 97 ∈ [0,478,539] := midStep r.e62 h93 h97 h96 (by decide +kernel)
  have h96 : z 96 ∈ [0,478,539,1017] := rightStep r.e62 h93 h97 h96 (by decide +kernel)
  have h113 : z 113 ∈ [0,478,539] := midStep r.e64 h96 h113 h112 (by decide +kernel)
  have h112 : z 112 ∈ [0,478,539] := rightStep r.e64 h96 h113 h112 (by decide +kernel)
  have h125 : z 125 ∈ [0,478,539] := midStep r.e76 h112 h125 h124 (by decide +kernel)
  have h124 : z 124 ∈ [0,478,539] := rightStep r.e76 h112 h125 h124 (by decide +kernel)
  have h95 : z 95 ∈ [0,478,539,1017] := leftStep r.e50 h95 h73 h94 (by decide +kernel)
  have h91 : z 91 ∈ [0,478,539] := leftStep r.e54 h91 h79 h90 (by decide +kernel)
  have h92 : z 92 ∈ [0,478,539,1017] := leftStep r.e58 h92 h86 h91 (by decide +kernel)
  have h101 : z 101 ∈ [0,478,539] := midStep r.e61 h92 h101 h100 (by decide +kernel)
  have h100 : z 100 ∈ [0,478,539] := rightStep r.e61 h92 h101 h100 (by decide +kernel)
  have h99 : z 99 ∈ [0,478,539] := midStep r.e63 h95 h99 h98 (by decide +kernel)
  have h98 : z 98 ∈ [0,478,539] := rightStep r.e63 h95 h99 h98 (by decide +kernel)
  have h102 : z 102 ∈ [478,539,1017,1078] := leftStep r.e66 h102 h98 h101 (by decide +kernel)
  have h114 : z 114 ∈ [478,539,1017,1078] := leftStep r.e68 h114 h100 h113 (by decide +kernel)
  have h104 : z 104 ∈ [0,478,539] := midStep r.e69 h102 h104 h103 (by decide +kernel)
  have h103 : z 103 ∈ [0,478,539] := rightStep r.e69 h102 h104 h103 (by decide +kernel)
  have h107 : z 107 ∈ [0,478,539] := midStep r.e70 h103 h107 h106 (by decide +kernel)
  have h106 : z 106 ∈ [0,478,539] := rightStep r.e70 h103 h107 h106 (by decide +kernel)
  have h116 : z 116 ∈ [0,478,539] := midStep r.e77 h114 h116 h115 (by decide +kernel)
  have h115 : z 115 ∈ [0,478,539] := rightStep r.e77 h114 h116 h115 (by decide +kernel)
  have h105 : z 105 ∈ [0,478,539] := leftStep r.e65 h105 h97 h104 (by decide +kernel)
  have h108 : z 108 ∈ [0,478,539,1017] := leftStep r.e71 h108 h105 h107 (by decide +kernel)
  have h117 : z 117 ∈ [0,478,539] := leftStep r.e72 h117 h106 h116 (by decide +kernel)
  have h109 : z 109 ∈ [478,539,1017,1078] := leftStep r.e67 h109 h99 h108 (by decide +kernel)
  have h111 : z 111 ∈ [0,478,539] := midStep r.e73 h109 h111 h110 (by decide +kernel)
  have h110 : z 110 ∈ [478,539,1017,1078] := rightStep r.e73 h109 h111 h110 (by decide +kernel)
  have h119 : z 119 ∈ [0,478,539] := midStep r.e74 h110 h119 h118 (by decide +kernel)
  have h118 : z 118 ∈ [0,478,539,1017] := rightStep r.e74 h110 h119 h118 (by decide +kernel)
  have h120 : z 120 ∈ [0,478,539,1017] := leftStep r.e78 h120 h115 h119 (by decide +kernel)
  have h122 : z 122 ∈ [0,478,539,1017] := midStep r.e80 h118 h122 h121 (by decide +kernel)
  have h121 : z 121 ∈ [0,478,539] := rightStep r.e80 h118 h122 h121 (by decide +kernel)
  have h123 : z 123 ∈ [539,1017,1078,1556] := leftStep r.e81 h123 h120 h122 (by decide +kernel)
  have h126 : z 126 ∈ [1017,1078,1556,1617] := leftStep r.e82 h126 h123 h125 (by decide +kernel)
  have h128 : z 128 ∈ [0,478,539] := midStep r.e84 h126 h128 h127 (by decide +kernel)
  have h127 : z 127 ∈ [478,539,1017,1078] := rightStep r.e84 h126 h128 h127 (by decide +kernel)
  have h132 : z 132 ∈ [0,478,539] := midStep r.e85 h127 h132 h131 (by decide +kernel)
  have h131 : z 131 ∈ [478,539,1017,1078] := rightStep r.e85 h127 h132 h131 (by decide +kernel)
  have h135 : z 135 ∈ [0,478,539] := midStep r.e87 h131 h135 h134 (by decide +kernel)
  have h134 : z 134 ∈ [0,478,539,1017] := rightStep r.e87 h131 h135 h134 (by decide +kernel)
  have h151 : z 151 ∈ [0,478,539] := midStep r.e89 h134 h151 h150 (by decide +kernel)
  have h150 : z 150 ∈ [0,478,539] := rightStep r.e89 h134 h151 h150 (by decide +kernel)
  have h163 : z 163 ∈ [0,478,539] := midStep r.e101 h150 h163 h162 (by decide +kernel)
  have h162 : z 162 ∈ [0,478,539] := rightStep r.e101 h150 h163 h162 (by decide +kernel)
  have h133 : z 133 ∈ [0,478,539,1017] := leftStep r.e75 h133 h111 h132 (by decide +kernel)
  have h129 : z 129 ∈ [0,478,539] := leftStep r.e79 h129 h117 h128 (by decide +kernel)
  have h130 : z 130 ∈ [0,478,539,1017] := leftStep r.e83 h130 h124 h129 (by decide +kernel)
  have h139 : z 139 ∈ [0,478,539] := midStep r.e86 h130 h139 h138 (by decide +kernel)
  have h138 : z 138 ∈ [0,478,539] := rightStep r.e86 h130 h139 h138 (by decide +kernel)
  have h137 : z 137 ∈ [0,478,539] := midStep r.e88 h133 h137 h136 (by decide +kernel)
  have h136 : z 136 ∈ [0,478,539] := rightStep r.e88 h133 h137 h136 (by decide +kernel)
  have h140 : z 140 ∈ [478,539,1017,1078] := leftStep r.e91 h140 h136 h139 (by decide +kernel)
  have h152 : z 152 ∈ [478,539,1017,1078] := leftStep r.e93 h152 h138 h151 (by decide +kernel)
  have h142 : z 142 ∈ [0,478,539] := midStep r.e94 h140 h142 h141 (by decide +kernel)
  have h141 : z 141 ∈ [0,478,539] := rightStep r.e94 h140 h142 h141 (by decide +kernel)
  have h145 : z 145 ∈ [0,478,539] := midStep r.e95 h141 h145 h144 (by decide +kernel)
  have h144 : z 144 ∈ [0,478,539] := rightStep r.e95 h141 h145 h144 (by decide +kernel)
  have h154 : z 154 ∈ [0,478,539] := midStep r.e102 h152 h154 h153 (by decide +kernel)
  have h153 : z 153 ∈ [0,478,539] := rightStep r.e102 h152 h154 h153 (by decide +kernel)
  have h143 : z 143 ∈ [0,478,539] := leftStep r.e90 h143 h135 h142 (by decide +kernel)
  have h146 : z 146 ∈ [0,478,539,1017] := leftStep r.e96 h146 h143 h145 (by decide +kernel)
  have h155 : z 155 ∈ [0,478,539] := leftStep r.e97 h155 h144 h154 (by decide +kernel)
  have h147 : z 147 ∈ [478,539,1017,1078] := leftStep r.e92 h147 h137 h146 (by decide +kernel)
  have h149 : z 149 ∈ [0,478,539] := midStep r.e98 h147 h149 h148 (by decide +kernel)
  have h148 : z 148 ∈ [478,539,1017,1078] := rightStep r.e98 h147 h149 h148 (by decide +kernel)
  have h157 : z 157 ∈ [0,478,539] := midStep r.e99 h148 h157 h156 (by decide +kernel)
  have h156 : z 156 ∈ [0,478,539,1017] := rightStep r.e99 h148 h157 h156 (by decide +kernel)
  have h158 : z 158 ∈ [0,478,539,1017] := leftStep r.e103 h158 h153 h157 (by decide +kernel)
  have h160 : z 160 ∈ [0,478,539,1017] := midStep r.e105 h156 h160 h159 (by decide +kernel)
  have h159 : z 159 ∈ [0,478,539] := rightStep r.e105 h156 h160 h159 (by decide +kernel)
  have h161 : z 161 ∈ [539,1017,1078,1556] := leftStep r.e106 h161 h158 h160 (by decide +kernel)
  have h164 : z 164 ∈ [1017,1078,1556,1617] := leftStep r.e107 h164 h161 h163 (by decide +kernel)
  have h166 : z 166 ∈ [0,478,539] := midStep r.e109 h164 h166 h165 (by decide +kernel)
  have h165 : z 165 ∈ [478,539,1017,1078] := rightStep r.e109 h164 h166 h165 (by decide +kernel)
  have h170 : z 170 ∈ [0,478,539] := midStep r.e110 h165 h170 h169 (by decide +kernel)
  have h169 : z 169 ∈ [478,539,1017,1078] := rightStep r.e110 h165 h170 h169 (by decide +kernel)
  have h173 : z 173 ∈ [0,478,539] := midStep r.e112 h169 h173 h172 (by decide +kernel)
  have h172 : z 172 ∈ [0,478,539,1017] := rightStep r.e112 h169 h173 h172 (by decide +kernel)
  have h189 : z 189 ∈ [0,478,539] := midStep r.e114 h172 h189 h188 (by decide +kernel)
  have h188 : z 188 ∈ [0,478,539] := rightStep r.e114 h172 h189 h188 (by decide +kernel)
  have h201 : z 201 ∈ [0,478,539] := midStep r.e126 h188 h201 h200 (by decide +kernel)
  have h200 : z 200 ∈ [0,478,539] := rightStep r.e126 h188 h201 h200 (by decide +kernel)
  have h171 : z 171 ∈ [0,478,539,1017] := leftStep r.e100 h171 h149 h170 (by decide +kernel)
  have h167 : z 167 ∈ [0,478,539] := leftStep r.e104 h167 h155 h166 (by decide +kernel)
  have h168 : z 168 ∈ [0,478,539,1017] := leftStep r.e108 h168 h162 h167 (by decide +kernel)
  have h177 : z 177 ∈ [0,478,539] := midStep r.e111 h168 h177 h176 (by decide +kernel)
  have h176 : z 176 ∈ [0,478,539] := rightStep r.e111 h168 h177 h176 (by decide +kernel)
  have h175 : z 175 ∈ [0,478,539] := midStep r.e113 h171 h175 h174 (by decide +kernel)
  have h174 : z 174 ∈ [0,478,539] := rightStep r.e113 h171 h175 h174 (by decide +kernel)
  have h178 : z 178 ∈ [478,539,1017,1078] := leftStep r.e116 h178 h174 h177 (by decide +kernel)
  have h190 : z 190 ∈ [478,539,1017,1078] := leftStep r.e118 h190 h176 h189 (by decide +kernel)
  have h180 : z 180 ∈ [0,478,539] := midStep r.e119 h178 h180 h179 (by decide +kernel)
  have h179 : z 179 ∈ [0,478,539] := rightStep r.e119 h178 h180 h179 (by decide +kernel)
  have h183 : z 183 ∈ [0,478,539] := midStep r.e120 h179 h183 h182 (by decide +kernel)
  have h182 : z 182 ∈ [0,478,539] := rightStep r.e120 h179 h183 h182 (by decide +kernel)
  have h192 : z 192 ∈ [0,478,539] := midStep r.e127 h190 h192 h191 (by decide +kernel)
  have h191 : z 191 ∈ [0,478,539] := rightStep r.e127 h190 h192 h191 (by decide +kernel)
  have h181 : z 181 ∈ [0,478,539] := leftStep r.e115 h181 h173 h180 (by decide +kernel)
  have h184 : z 184 ∈ [0,478,539,1017] := leftStep r.e121 h184 h181 h183 (by decide +kernel)
  have h193 : z 193 ∈ [0,478,539] := leftStep r.e122 h193 h182 h192 (by decide +kernel)
  have h185 : z 185 ∈ [478,539,1017,1078] := leftStep r.e117 h185 h175 h184 (by decide +kernel)
  have h187 : z 187 ∈ [0,478,539] := midStep r.e123 h185 h187 h186 (by decide +kernel)
  have h186 : z 186 ∈ [478,539,1017,1078] := rightStep r.e123 h185 h187 h186 (by decide +kernel)
  have h195 : z 195 ∈ [0,478,539] := midStep r.e124 h186 h195 h194 (by decide +kernel)
  have h194 : z 194 ∈ [0,478,539,1017] := rightStep r.e124 h186 h195 h194 (by decide +kernel)
  have h196 : z 196 ∈ [0,478,539,1017] := leftStep r.e128 h196 h191 h195 (by decide +kernel)
  have h198 : z 198 ∈ [0,478,539,1017] := midStep r.e130 h194 h198 h197 (by decide +kernel)
  have h197 : z 197 ∈ [0,478,539] := rightStep r.e130 h194 h198 h197 (by decide +kernel)
  have h199 : z 199 ∈ [539,1017,1078,1556] := leftStep r.e131 h199 h196 h198 (by decide +kernel)
  have h202 : z 202 ∈ [1017,1078,1556,1617] := leftStep r.e132 h202 h199 h201 (by decide +kernel)
  have h204 : z 204 ∈ [0,478,539] := midStep r.e134 h202 h204 h203 (by decide +kernel)
  have h203 : z 203 ∈ [478,539,1017,1078] := rightStep r.e134 h202 h204 h203 (by decide +kernel)
  have h208 : z 208 ∈ [0,478,539] := midStep r.e135 h203 h208 h207 (by decide +kernel)
  have h207 : z 207 ∈ [478,539,1017,1078] := rightStep r.e135 h203 h208 h207 (by decide +kernel)
  have h211 : z 211 ∈ [0,478,539] := midStep r.e137 h207 h211 h210 (by decide +kernel)
  have h210 : z 210 ∈ [0,478,539,1017] := rightStep r.e137 h207 h211 h210 (by decide +kernel)
  have h219 : z 219 ∈ [0,478,539] := midStep r.e139 h210 h219 h218 (by decide +kernel)
  have h218 : z 218 ∈ [0,478,539,1017] := rightStep r.e139 h210 h219 h218 (by decide +kernel)
  have h209 : z 209 ∈ [0,478,539,1017] := leftStep r.e125 h209 h187 h208 (by decide +kernel)
  have h205 : z 205 ∈ [0,478,539] := leftStep r.e129 h205 h193 h204 (by decide +kernel)
  have h206 : z 206 ∈ [0,478,539,1017] := leftStep r.e133 h206 h200 h205 (by decide +kernel)
  have h213 : z 213 ∈ [0,478,539] := midStep r.e136 h206 h213 h212 (by decide +kernel)
  have h212 : z 212 ∈ [0,478,539] := rightStep r.e136 h206 h213 h212 (by decide +kernel)
  have h215 : z 215 ∈ [0,478,539] := midStep r.e138 h209 h215 h214 (by decide +kernel)
  have h214 : z 214 ∈ [0,478,539] := rightStep r.e138 h209 h215 h214 (by decide +kernel)
  have h216 : z 216 ∈ [0,478,539] := leftStep r.e141 h216 h212 h215 (by decide +kernel)
  have h220 : z 220 ∈ [0,478,539] := leftStep r.e142 h220 h213 h219 (by decide +kernel)
  have h217 : z 217 ∈ [0,478,539] := midStep r.e144 h216 h217 h227 (by decide +kernel)
  have h222 : z 222 ∈ [0,478,539] := midStep r.e145 h217 h222 h221 (by decide +kernel)
  have h221 : z 221 ∈ [0,478,539] := rightStep r.e145 h217 h222 h221 (by decide +kernel)
  have h223 : z 223 ∈ [478,539,1017,1078] := leftStep r.e147 h223 h220 h222 (by decide +kernel)
  have h224 : z 224 ∈ [539,1017,1078,1556] := leftStep r.e143 h224 h214 h223 (by decide +kernel)
  have h225 : z 225 ∈ [539,1017,1078,1556] := leftStep r.e140 h225 h211 h224 (by decide +kernel)
  have h226 : z 226 ∈ [1017,1078,1556,1617] := leftStep r.e146 h226 h218 h225 (by decide +kernel)
  rcases divide h4 with h4|h4
  · have h5 : z 5 ∈ [478] := midStep r.e3 h3 h5 h4 (by decide +kernel)
    have h14 : z 14 ∈ [539] := leftStep r.e4 h14 h4 h13 (by decide +kernel)
    have h13 : z 13 ∈ [539] := rightStep r.e4 h14 h4 h13 (by decide +kernel)
    have h8 : z 8 ∈ [478] := leftStep r.e5 h8 h5 h7 (by decide +kernel)
    have h7 : z 7 ∈ [0] := rightStep r.e5 h8 h5 h7 (by decide +kernel)
    have h10 : z 10 ∈ [539] := leftStep r.e8 h10 h13 h12 (by decide +kernel)
    have h12 : z 12 ∈ [0] := rightStep r.e8 h10 h13 h12 (by decide +kernel)
    have h16 : z 16 ∈ [539] := midStep r.e11 h14 h16 h15 (by decide +kernel)
    have h9 : z 9 ∈ [1017] := leftStep r.e0 h9 h0 h8 (by decide +kernel)
    have h6 : z 6 ∈ [539] := rightStep r.e1 h1 h7 h6 (by decide +kernel)
    have h11 : z 11 ∈ [0] := midStep r.e2 h2 h11 h10 (by decide +kernel)
    exact clash r.e6 h17 h6 h16 (by decide +kernel)
  · have h5 : z 5 ∈ [0] := midStep r.e3 h3 h5 h4 (by decide +kernel)
    have h14 : z 14 ∈ [478] := leftStep r.e4 h14 h4 h13 (by decide +kernel)
    have h13 : z 13 ∈ [0] := rightStep r.e4 h14 h4 h13 (by decide +kernel)
    have h8 : z 8 ∈ [539] := leftStep r.e5 h8 h5 h7 (by decide +kernel)
    have h7 : z 7 ∈ [539] := rightStep r.e5 h8 h5 h7 (by decide +kernel)
    have h16 : z 16 ∈ [478] := midStep r.e11 h14 h16 h15 (by decide +kernel)
    have h9 : z 9 ∈ [1078] := leftStep r.e0 h9 h0 h8 (by decide +kernel)
    have h6 : z 6 ∈ [0] := rightStep r.e1 h1 h7 h6 (by decide +kernel)
    have h17 : z 17 ∈ [478] := leftStep r.e6 h17 h6 h16 (by decide +kernel)
    have h18 : z 18 ∈ [1078] := leftStep r.e7 h18 h9 h15 (by decide +kernel)
    have h25 : z 25 ∈ [0,478] := midStep r.e12 h17 h25 h24 (by decide +kernel)
    have h24 : z 24 ∈ [0,478] := rightStep r.e12 h17 h25 h24 (by decide +kernel)
    have h20 : z 20 ∈ [539] := midStep r.e13 h18 h20 h19 (by decide +kernel)
    have h19 : z 19 ∈ [539] := rightStep r.e13 h18 h20 h19 (by decide +kernel)
    have h37 : z 37 ∈ [0,539] := midStep r.e14 h19 h37 h36 (by decide +kernel)
    have h36 : z 36 ∈ [0,539] := rightStep r.e14 h19 h37 h36 (by decide +kernel)
    have h26 : z 26 ∈ [478,539,1017] := leftStep r.e16 h26 h22 h25 (by decide +kernel)
    have h38 : z 38 ∈ [478,539,1017] := leftStep r.e18 h38 h24 h37 (by decide +kernel)
    have h49 : z 49 ∈ [0,539] := midStep r.e26 h36 h49 h48 (by decide +kernel)
    have h48 : z 48 ∈ [0,539] := rightStep r.e26 h36 h49 h48 (by decide +kernel)
    have h21 : z 21 ∈ [539] := leftStep r.e9 h21 h11 h20 (by decide +kernel)
    have h11 : z 11 ∈ [0] := midStep r.e9 h21 h11 h20 (by decide +kernel)
    have h23 : z 23 ∈ [0,539] := midStep r.e15 h21 h23 h22 (by decide +kernel)
    have h22 : z 22 ∈ [0,539] := rightStep r.e15 h21 h23 h22 (by decide +kernel)
    have h10 : z 10 ∈ [539] := rightStep r.e2 h2 h11 h10 (by decide +kernel)
    have h12 : z 12 ∈ [539] := rightStep r.e8 h10 h13 h12 (by decide +kernel)
    have h29 : z 29 ∈ [539] := leftStep r.e10 h29 h12 h28 (by decide +kernel)
    have h28 : z 28 ∈ [0] := rightStep r.e10 h29 h12 h28 (by decide +kernel)
    have h26 : z 26 ∈ [478,539] := leftStep r.e19 h26 h28 h27 (by decide +kernel)
    have h27 : z 27 ∈ [478,539] := rightStep r.e19 h26 h28 h27 (by decide +kernel)
    have h32 : z 32 ∈ [539,1017] := leftStep r.e21 h32 h29 h31 (by decide +kernel)
    have h31 : z 31 ∈ [0,478] := rightStep r.e21 h32 h29 h31 (by decide +kernel)
    have h33 : z 33 ∈ [539,1017,1078] := leftStep r.e17 h33 h23 h32 (by decide +kernel)
    rcases divide h22 with h22|h22
    · have h23 : z 23 ∈ [539] := midStep r.e15 h21 h23 h22 (by decide +kernel)
      have h26 : z 26 ∈ [478] := leftStep r.e16 h26 h22 h25 (by decide +kernel)
      have h25 : z 25 ∈ [478] := rightStep r.e16 h26 h22 h25 (by decide +kernel)
      have h33 : z 33 ∈ [1078] := leftStep r.e17 h33 h23 h32 (by decide +kernel)
      have h32 : z 32 ∈ [539] := rightStep r.e17 h33 h23 h32 (by decide +kernel)
      have h27 : z 27 ∈ [478] := rightStep r.e19 h26 h28 h27 (by decide +kernel)
      have h30 : z 30 ∈ [0,478] := rightStep r.e20 h27 h31 h30 (by decide +kernel)
      have h31 : z 31 ∈ [0] := rightStep r.e21 h32 h29 h31 (by decide +kernel)
      have h35 : z 35 ∈ [0,539] := midStep r.e23 h33 h35 h34 (by decide +kernel)
      have h34 : z 34 ∈ [539,1078] := rightStep r.e23 h33 h35 h34 (by decide +kernel)
      have h43 : z 43 ∈ [0,539] := midStep r.e24 h34 h43 h42 (by decide +kernel)
      have h42 : z 42 ∈ [0,539] := rightStep r.e24 h34 h43 h42 (by decide +kernel)
      have h46 : z 46 ∈ [0,539] := midStep r.e30 h42 h46 h45 (by decide +kernel)
      have h45 : z 45 ∈ [0,539] := rightStep r.e30 h42 h46 h45 (by decide +kernel)
      have h24 : z 24 ∈ [0] := rightStep r.e12 h17 h25 h24 (by decide +kernel)
      have h38 : z 38 ∈ [539] := leftStep r.e18 h38 h24 h37 (by decide +kernel)
      have h37 : z 37 ∈ [539] := rightStep r.e18 h38 h24 h37 (by decide +kernel)
      have h30 : z 30 ∈ [478] := rightStep r.e20 h27 h31 h30 (by decide +kernel)
      have h41 : z 41 ∈ [478] := leftStep r.e22 h41 h30 h40 (by decide +kernel)
      have h40 : z 40 ∈ [0] := rightStep r.e22 h41 h30 h40 (by decide +kernel)
      have h39 : z 39 ∈ [539] := rightStep r.e27 h38 h40 h39 (by decide +kernel)
      have h44 : z 44 ∈ [539] := leftStep r.e28 h44 h39 h43 (by decide +kernel)
      have h43 : z 43 ∈ [0] := rightStep r.e28 h44 h39 h43 (by decide +kernel)
      have h53 : z 53 ∈ [478] := leftStep r.e29 h53 h41 h52 (by decide +kernel)
      have h52 : z 52 ∈ [0] := rightStep r.e29 h53 h41 h52 (by decide +kernel)
      have h47 : z 47 ∈ [539,1078] := leftStep r.e31 h47 h44 h46 (by decide +kernel)
      have h50 : z 50 ∈ [1078,1617] := leftStep r.e32 h50 h47 h49 (by decide +kernel)
      have h54 : z 54 ∈ [478,1017] := leftStep r.e33 h54 h48 h53 (by decide +kernel)
      have h50 : z 50 ∈ [1078] := leftStep r.e34 h50 h52 h51 (by decide +kernel)
      have h51 : z 51 ∈ [1078] := rightStep r.e34 h50 h52 h51 (by decide +kernel)
      have h56 : z 56 ∈ [0,539] := midStep r.e35 h51 h56 h55 (by decide +kernel)
      have h55 : z 55 ∈ [539,1078] := rightStep r.e35 h51 h56 h55 (by decide +kernel)
      have h59 : z 59 ∈ [0,539] := midStep r.e37 h55 h59 h58 (by decide +kernel)
      have h58 : z 58 ∈ [0,539] := rightStep r.e37 h55 h59 h58 (by decide +kernel)
      have h75 : z 75 ∈ [0,539] := midStep r.e39 h58 h75 h74 (by decide +kernel)
      have h74 : z 74 ∈ [0,539] := rightStep r.e39 h58 h75 h74 (by decide +kernel)
      have h87 : z 87 ∈ [0,539] := midStep r.e51 h74 h87 h86 (by decide +kernel)
      have h86 : z 86 ∈ [0,539] := rightStep r.e51 h74 h87 h86 (by decide +kernel)
      have h36 : z 36 ∈ [0] := rightStep r.e14 h19 h37 h36 (by decide +kernel)
      have h34 : z 34 ∈ [539] := leftStep r.e24 h34 h43 h42 (by decide +kernel)
      have h42 : z 42 ∈ [539] := rightStep r.e24 h34 h43 h42 (by decide +kernel)
      have h57 : z 57 ∈ [0,539] := leftStep r.e25 h57 h35 h56 (by decide +kernel)
      have h49 : z 49 ∈ [0] := midStep r.e26 h36 h49 h48 (by decide +kernel)
      have h48 : z 48 ∈ [0] := rightStep r.e26 h36 h49 h48 (by decide +kernel)
      have h47 : z 47 ∈ [1078] := midStep r.e32 h50 h47 h49 (by decide +kernel)
      have h54 : z 54 ∈ [478] := leftStep r.e33 h54 h48 h53 (by decide +kernel)
      have h63 : z 63 ∈ [0,478] := midStep r.e36 h54 h63 h62 (by decide +kernel)
      have h62 : z 62 ∈ [0,478] := rightStep r.e36 h54 h63 h62 (by decide +kernel)
      have h61 : z 61 ∈ [0,539] := midStep r.e38 h57 h61 h60 (by decide +kernel)
      have h60 : z 60 ∈ [0,539] := rightStep r.e38 h57 h61 h60 (by decide +kernel)
      have h64 : z 64 ∈ [478,539,1017] := leftStep r.e41 h64 h60 h63 (by decide +kernel)
      have h76 : z 76 ∈ [478,539,1017] := leftStep r.e43 h76 h62 h75 (by decide +kernel)
      have h35 : z 35 ∈ [539] := midStep r.e23 h33 h35 h34 (by decide +kernel)
      have h57 : z 57 ∈ [539] := leftStep r.e25 h57 h35 h56 (by decide +kernel)
      have h56 : z 56 ∈ [0] := rightStep r.e25 h57 h35 h56 (by decide +kernel)
      have h46 : z 46 ∈ [539] := rightStep r.e31 h47 h44 h46 (by decide +kernel)
      have h55 : z 55 ∈ [1078] := rightStep r.e35 h51 h56 h55 (by decide +kernel)
      have h59 : z 59 ∈ [539] := midStep r.e37 h55 h59 h58 (by decide +kernel)
      have h58 : z 58 ∈ [539] := rightStep r.e37 h55 h59 h58 (by decide +kernel)
      have h67 : z 67 ∈ [539] := leftStep r.e40 h67 h59 h66 (by decide +kernel)
      have h66 : z 66 ∈ [0] := rightStep r.e40 h67 h59 h66 (by decide +kernel)
      have h64 : z 64 ∈ [478,539] := leftStep r.e44 h64 h66 h65 (by decide +kernel)
      have h65 : z 65 ∈ [478,539] := rightStep r.e44 h64 h66 h65 (by decide +kernel)
      have h70 : z 70 ∈ [539,1017] := leftStep r.e46 h70 h67 h69 (by decide +kernel)
      have h69 : z 69 ∈ [0,478] := rightStep r.e46 h70 h67 h69 (by decide +kernel)
      have h45 : z 45 ∈ [0] := rightStep r.e30 h42 h46 h45 (by decide +kernel)
      have h71 : z 71 ∈ [539,1017,1078] := leftStep r.e42 h71 h61 h70 (by decide +kernel)
      rcases divide h60 with h60|h60
      · have h61 : z 61 ∈ [539] := midStep r.e38 h57 h61 h60 (by decide +kernel)
        have h64 : z 64 ∈ [478] := leftStep r.e41 h64 h60 h63 (by decide +kernel)
        have h63 : z 63 ∈ [478] := rightStep r.e41 h64 h60 h63 (by decide +kernel)
        have h71 : z 71 ∈ [1078] := leftStep r.e42 h71 h61 h70 (by decide +kernel)
        have h70 : z 70 ∈ [539] := rightStep r.e42 h71 h61 h70 (by decide +kernel)
        have h65 : z 65 ∈ [478] := rightStep r.e44 h64 h66 h65 (by decide +kernel)
        have h68 : z 68 ∈ [0,478] := rightStep r.e45 h65 h69 h68 (by decide +kernel)
        have h69 : z 69 ∈ [0] := rightStep r.e46 h70 h67 h69 (by decide +kernel)
        have h73 : z 73 ∈ [0,539] := midStep r.e48 h71 h73 h72 (by decide +kernel)
        have h72 : z 72 ∈ [539,1078] := rightStep r.e48 h71 h73 h72 (by decide +kernel)
        have h81 : z 81 ∈ [0,539] := midStep r.e49 h72 h81 h80 (by decide +kernel)
        have h80 : z 80 ∈ [0,539] := rightStep r.e49 h72 h81 h80 (by decide +kernel)
        have h84 : z 84 ∈ [0,539] := midStep r.e55 h80 h84 h83 (by decide +kernel)
        have h83 : z 83 ∈ [0,539] := rightStep r.e55 h80 h84 h83 (by decide +kernel)
        have h62 : z 62 ∈ [0] := rightStep r.e36 h54 h63 h62 (by decide +kernel)
        have h76 : z 76 ∈ [539] := leftStep r.e43 h76 h62 h75 (by decide +kernel)
        have h75 : z 75 ∈ [539] := rightStep r.e43 h76 h62 h75 (by decide +kernel)
        have h68 : z 68 ∈ [478] := rightStep r.e45 h65 h69 h68 (by decide +kernel)
        have h79 : z 79 ∈ [478] := leftStep r.e47 h79 h68 h78 (by decide +kernel)
        have h78 : z 78 ∈ [0] := rightStep r.e47 h79 h68 h78 (by decide +kernel)
        have h77 : z 77 ∈ [539] := rightStep r.e52 h76 h78 h77 (by decide +kernel)
        have h82 : z 82 ∈ [539] := leftStep r.e53 h82 h77 h81 (by decide +kernel)
        have h81 : z 81 ∈ [0] := rightStep r.e53 h82 h77 h81 (by decide +kernel)
        have h91 : z 91 ∈ [478] := leftStep r.e54 h91 h79 h90 (by decide +kernel)
        have h90 : z 90 ∈ [0] := rightStep r.e54 h91 h79 h90 (by decide +kernel)
        have h85 : z 85 ∈ [539,1078] := leftStep r.e56 h85 h82 h84 (by decide +kernel)
        have h88 : z 88 ∈ [1078,1617] := leftStep r.e57 h88 h85 h87 (by decide +kernel)
        have h92 : z 92 ∈ [478,1017] := leftStep r.e58 h92 h86 h91 (by decide +kernel)
        have h88 : z 88 ∈ [1078] := leftStep r.e59 h88 h90 h89 (by decide +kernel)
        have h89 : z 89 ∈ [1078] := rightStep r.e59 h88 h90 h89 (by decide +kernel)
        have h94 : z 94 ∈ [0,539] := midStep r.e60 h89 h94 h93 (by decide +kernel)
        have h93 : z 93 ∈ [539,1078] := rightStep r.e60 h89 h94 h93 (by decide +kernel)
        have h97 : z 97 ∈ [0,539] := midStep r.e62 h93 h97 h96 (by decide +kernel)
        have h96 : z 96 ∈ [0,539] := rightStep r.e62 h93 h97 h96 (by decide +kernel)
        have h113 : z 113 ∈ [0,539] := midStep r.e64 h96 h113 h112 (by decide +kernel)
        have h112 : z 112 ∈ [0,539] := rightStep r.e64 h96 h113 h112 (by decide +kernel)
        have h125 : z 125 ∈ [0,539] := midStep r.e76 h112 h125 h124 (by decide +kernel)
        have h124 : z 124 ∈ [0,539] := rightStep r.e76 h112 h125 h124 (by decide +kernel)
        have h74 : z 74 ∈ [0] := rightStep r.e39 h58 h75 h74 (by decide +kernel)
        have h72 : z 72 ∈ [539] := leftStep r.e49 h72 h81 h80 (by decide +kernel)
        have h80 : z 80 ∈ [539] := rightStep r.e49 h72 h81 h80 (by decide +kernel)
        have h95 : z 95 ∈ [0,539] := leftStep r.e50 h95 h73 h94 (by decide +kernel)
        have h87 : z 87 ∈ [0] := midStep r.e51 h74 h87 h86 (by decide +kernel)
        have h86 : z 86 ∈ [0] := rightStep r.e51 h74 h87 h86 (by decide +kernel)
        have h85 : z 85 ∈ [1078] := midStep r.e57 h88 h85 h87 (by decide +kernel)
        have h92 : z 92 ∈ [478] := leftStep r.e58 h92 h86 h91 (by decide +kernel)
        have h101 : z 101 ∈ [0,478] := midStep r.e61 h92 h101 h100 (by decide +kernel)
        have h100 : z 100 ∈ [0,478] := rightStep r.e61 h92 h101 h100 (by decide +kernel)
        have h99 : z 99 ∈ [0,539] := midStep r.e63 h95 h99 h98 (by decide +kernel)
        have h98 : z 98 ∈ [0,539] := rightStep r.e63 h95 h99 h98 (by decide +kernel)
        have h102 : z 102 ∈ [478,539,1017] := leftStep r.e66 h102 h98 h101 (by decide +kernel)
        have h114 : z 114 ∈ [478,539,1017] := leftStep r.e68 h114 h100 h113 (by decide +kernel)
        have h73 : z 73 ∈ [539] := midStep r.e48 h71 h73 h72 (by decide +kernel)
        have h95 : z 95 ∈ [539] := leftStep r.e50 h95 h73 h94 (by decide +kernel)
        have h94 : z 94 ∈ [0] := rightStep r.e50 h95 h73 h94 (by decide +kernel)
        have h84 : z 84 ∈ [539] := rightStep r.e56 h85 h82 h84 (by decide +kernel)
        have h93 : z 93 ∈ [1078] := rightStep r.e60 h89 h94 h93 (by decide +kernel)
        have h97 : z 97 ∈ [539] := midStep r.e62 h93 h97 h96 (by decide +kernel)
        have h96 : z 96 ∈ [539] := rightStep r.e62 h93 h97 h96 (by decide +kernel)
        have h105 : z 105 ∈ [539] := leftStep r.e65 h105 h97 h104 (by decide +kernel)
        have h104 : z 104 ∈ [0] := rightStep r.e65 h105 h97 h104 (by decide +kernel)
        have h102 : z 102 ∈ [478,539] := leftStep r.e69 h102 h104 h103 (by decide +kernel)
        have h103 : z 103 ∈ [478,539] := rightStep r.e69 h102 h104 h103 (by decide +kernel)
        have h108 : z 108 ∈ [539,1017] := leftStep r.e71 h108 h105 h107 (by decide +kernel)
        have h107 : z 107 ∈ [0,478] := rightStep r.e71 h108 h105 h107 (by decide +kernel)
        have h83 : z 83 ∈ [0] := rightStep r.e55 h80 h84 h83 (by decide +kernel)
        have h109 : z 109 ∈ [539,1017,1078] := leftStep r.e67 h109 h99 h108 (by decide +kernel)
        rcases divide h98 with h98|h98
        · have h99 : z 99 ∈ [539] := midStep r.e63 h95 h99 h98 (by decide +kernel)
          have h102 : z 102 ∈ [478] := leftStep r.e66 h102 h98 h101 (by decide +kernel)
          have h101 : z 101 ∈ [478] := rightStep r.e66 h102 h98 h101 (by decide +kernel)
          have h109 : z 109 ∈ [1078] := leftStep r.e67 h109 h99 h108 (by decide +kernel)
          have h108 : z 108 ∈ [539] := rightStep r.e67 h109 h99 h108 (by decide +kernel)
          have h103 : z 103 ∈ [478] := rightStep r.e69 h102 h104 h103 (by decide +kernel)
          have h106 : z 106 ∈ [0,478] := rightStep r.e70 h103 h107 h106 (by decide +kernel)
          have h107 : z 107 ∈ [0] := rightStep r.e71 h108 h105 h107 (by decide +kernel)
          have h111 : z 111 ∈ [0,539] := midStep r.e73 h109 h111 h110 (by decide +kernel)
          have h110 : z 110 ∈ [539,1078] := rightStep r.e73 h109 h111 h110 (by decide +kernel)
          have h119 : z 119 ∈ [0,539] := midStep r.e74 h110 h119 h118 (by decide +kernel)
          have h118 : z 118 ∈ [0,539] := rightStep r.e74 h110 h119 h118 (by decide +kernel)
          have h122 : z 122 ∈ [0,539] := midStep r.e80 h118 h122 h121 (by decide +kernel)
          have h121 : z 121 ∈ [0,539] := rightStep r.e80 h118 h122 h121 (by decide +kernel)
          have h100 : z 100 ∈ [0] := rightStep r.e61 h92 h101 h100 (by decide +kernel)
          have h114 : z 114 ∈ [539] := leftStep r.e68 h114 h100 h113 (by decide +kernel)
          have h113 : z 113 ∈ [539] := rightStep r.e68 h114 h100 h113 (by decide +kernel)
          have h106 : z 106 ∈ [478] := rightStep r.e70 h103 h107 h106 (by decide +kernel)
          have h117 : z 117 ∈ [478] := leftStep r.e72 h117 h106 h116 (by decide +kernel)
          have h116 : z 116 ∈ [0] := rightStep r.e72 h117 h106 h116 (by decide +kernel)
          have h115 : z 115 ∈ [539] := rightStep r.e77 h114 h116 h115 (by decide +kernel)
          have h120 : z 120 ∈ [539] := leftStep r.e78 h120 h115 h119 (by decide +kernel)
          have h119 : z 119 ∈ [0] := rightStep r.e78 h120 h115 h119 (by decide +kernel)
          have h129 : z 129 ∈ [478] := leftStep r.e79 h129 h117 h128 (by decide +kernel)
          have h128 : z 128 ∈ [0] := rightStep r.e79 h129 h117 h128 (by decide +kernel)
          have h123 : z 123 ∈ [539,1078] := leftStep r.e81 h123 h120 h122 (by decide +kernel)
          have h126 : z 126 ∈ [1078,1617] := leftStep r.e82 h126 h123 h125 (by decide +kernel)
          have h130 : z 130 ∈ [478,1017] := leftStep r.e83 h130 h124 h129 (by decide +kernel)
          have h126 : z 126 ∈ [1078] := leftStep r.e84 h126 h128 h127 (by decide +kernel)
          have h127 : z 127 ∈ [1078] := rightStep r.e84 h126 h128 h127 (by decide +kernel)
          have h132 : z 132 ∈ [0,539] := midStep r.e85 h127 h132 h131 (by decide +kernel)
          have h131 : z 131 ∈ [539,1078] := rightStep r.e85 h127 h132 h131 (by decide +kernel)
          have h135 : z 135 ∈ [0,539] := midStep r.e87 h131 h135 h134 (by decide +kernel)
          have h134 : z 134 ∈ [0,539] := rightStep r.e87 h131 h135 h134 (by decide +kernel)
          have h151 : z 151 ∈ [0,539] := midStep r.e89 h134 h151 h150 (by decide +kernel)
          have h150 : z 150 ∈ [0,539] := rightStep r.e89 h134 h151 h150 (by decide +kernel)
          have h163 : z 163 ∈ [0,539] := midStep r.e101 h150 h163 h162 (by decide +kernel)
          have h162 : z 162 ∈ [0,539] := rightStep r.e101 h150 h163 h162 (by decide +kernel)
          have h112 : z 112 ∈ [0] := rightStep r.e64 h96 h113 h112 (by decide +kernel)
          have h110 : z 110 ∈ [539] := leftStep r.e74 h110 h119 h118 (by decide +kernel)
          have h118 : z 118 ∈ [539] := rightStep r.e74 h110 h119 h118 (by decide +kernel)
          have h133 : z 133 ∈ [0,539] := leftStep r.e75 h133 h111 h132 (by decide +kernel)
          have h125 : z 125 ∈ [0] := midStep r.e76 h112 h125 h124 (by decide +kernel)
          have h124 : z 124 ∈ [0] := rightStep r.e76 h112 h125 h124 (by decide +kernel)
          have h123 : z 123 ∈ [1078] := midStep r.e82 h126 h123 h125 (by decide +kernel)
          have h130 : z 130 ∈ [478] := leftStep r.e83 h130 h124 h129 (by decide +kernel)
          have h139 : z 139 ∈ [0,478] := midStep r.e86 h130 h139 h138 (by decide +kernel)
          have h138 : z 138 ∈ [0,478] := rightStep r.e86 h130 h139 h138 (by decide +kernel)
          have h137 : z 137 ∈ [0,539] := midStep r.e88 h133 h137 h136 (by decide +kernel)
          have h136 : z 136 ∈ [0,539] := rightStep r.e88 h133 h137 h136 (by decide +kernel)
          have h140 : z 140 ∈ [478,539,1017] := leftStep r.e91 h140 h136 h139 (by decide +kernel)
          have h152 : z 152 ∈ [478,539,1017] := leftStep r.e93 h152 h138 h151 (by decide +kernel)
          have h111 : z 111 ∈ [539] := midStep r.e73 h109 h111 h110 (by decide +kernel)
          have h133 : z 133 ∈ [539] := leftStep r.e75 h133 h111 h132 (by decide +kernel)
          have h132 : z 132 ∈ [0] := rightStep r.e75 h133 h111 h132 (by decide +kernel)
          have h122 : z 122 ∈ [539] := rightStep r.e81 h123 h120 h122 (by decide +kernel)
          have h131 : z 131 ∈ [1078] := rightStep r.e85 h127 h132 h131 (by decide +kernel)
          have h135 : z 135 ∈ [539] := midStep r.e87 h131 h135 h134 (by decide +kernel)
          have h134 : z 134 ∈ [539] := rightStep r.e87 h131 h135 h134 (by decide +kernel)
          have h143 : z 143 ∈ [539] := leftStep r.e90 h143 h135 h142 (by decide +kernel)
          have h142 : z 142 ∈ [0] := rightStep r.e90 h143 h135 h142 (by decide +kernel)
          have h140 : z 140 ∈ [478,539] := leftStep r.e94 h140 h142 h141 (by decide +kernel)
          have h141 : z 141 ∈ [478,539] := rightStep r.e94 h140 h142 h141 (by decide +kernel)
          have h146 : z 146 ∈ [539,1017] := leftStep r.e96 h146 h143 h145 (by decide +kernel)
          have h145 : z 145 ∈ [0,478] := rightStep r.e96 h146 h143 h145 (by decide +kernel)
          have h121 : z 121 ∈ [0] := rightStep r.e80 h118 h122 h121 (by decide +kernel)
          have h147 : z 147 ∈ [539,1017,1078] := leftStep r.e92 h147 h137 h146 (by decide +kernel)
          rcases divide h136 with h136|h136
          · have h137 : z 137 ∈ [539] := midStep r.e88 h133 h137 h136 (by decide +kernel)
            have h140 : z 140 ∈ [478] := leftStep r.e91 h140 h136 h139 (by decide +kernel)
            have h139 : z 139 ∈ [478] := rightStep r.e91 h140 h136 h139 (by decide +kernel)
            have h147 : z 147 ∈ [1078] := leftStep r.e92 h147 h137 h146 (by decide +kernel)
            have h146 : z 146 ∈ [539] := rightStep r.e92 h147 h137 h146 (by decide +kernel)
            have h141 : z 141 ∈ [478] := rightStep r.e94 h140 h142 h141 (by decide +kernel)
            have h144 : z 144 ∈ [0,478] := rightStep r.e95 h141 h145 h144 (by decide +kernel)
            have h145 : z 145 ∈ [0] := rightStep r.e96 h146 h143 h145 (by decide +kernel)
            have h149 : z 149 ∈ [0,539] := midStep r.e98 h147 h149 h148 (by decide +kernel)
            have h148 : z 148 ∈ [539,1078] := rightStep r.e98 h147 h149 h148 (by decide +kernel)
            have h157 : z 157 ∈ [0,539] := midStep r.e99 h148 h157 h156 (by decide +kernel)
            have h156 : z 156 ∈ [0,539] := rightStep r.e99 h148 h157 h156 (by decide +kernel)
            have h160 : z 160 ∈ [0,539] := midStep r.e105 h156 h160 h159 (by decide +kernel)
            have h159 : z 159 ∈ [0,539] := rightStep r.e105 h156 h160 h159 (by decide +kernel)
            have h138 : z 138 ∈ [0] := rightStep r.e86 h130 h139 h138 (by decide +kernel)
            have h152 : z 152 ∈ [539] := leftStep r.e93 h152 h138 h151 (by decide +kernel)
            have h151 : z 151 ∈ [539] := rightStep r.e93 h152 h138 h151 (by decide +kernel)
            have h144 : z 144 ∈ [478] := rightStep r.e95 h141 h145 h144 (by decide +kernel)
            have h155 : z 155 ∈ [478] := leftStep r.e97 h155 h144 h154 (by decide +kernel)
            have h154 : z 154 ∈ [0] := rightStep r.e97 h155 h144 h154 (by decide +kernel)
            have h153 : z 153 ∈ [539] := rightStep r.e102 h152 h154 h153 (by decide +kernel)
            have h158 : z 158 ∈ [539] := leftStep r.e103 h158 h153 h157 (by decide +kernel)
            have h157 : z 157 ∈ [0] := rightStep r.e103 h158 h153 h157 (by decide +kernel)
            have h167 : z 167 ∈ [478] := leftStep r.e104 h167 h155 h166 (by decide +kernel)
            have h166 : z 166 ∈ [0] := rightStep r.e104 h167 h155 h166 (by decide +kernel)
            have h161 : z 161 ∈ [539,1078] := leftStep r.e106 h161 h158 h160 (by decide +kernel)
            have h164 : z 164 ∈ [1078,1617] := leftStep r.e107 h164 h161 h163 (by decide +kernel)
            have h168 : z 168 ∈ [478,1017] := leftStep r.e108 h168 h162 h167 (by decide +kernel)
            have h164 : z 164 ∈ [1078] := leftStep r.e109 h164 h166 h165 (by decide +kernel)
            have h165 : z 165 ∈ [1078] := rightStep r.e109 h164 h166 h165 (by decide +kernel)
            have h170 : z 170 ∈ [0,539] := midStep r.e110 h165 h170 h169 (by decide +kernel)
            have h169 : z 169 ∈ [539,1078] := rightStep r.e110 h165 h170 h169 (by decide +kernel)
            have h173 : z 173 ∈ [0,539] := midStep r.e112 h169 h173 h172 (by decide +kernel)
            have h172 : z 172 ∈ [0,539] := rightStep r.e112 h169 h173 h172 (by decide +kernel)
            have h189 : z 189 ∈ [0,539] := midStep r.e114 h172 h189 h188 (by decide +kernel)
            have h188 : z 188 ∈ [0,539] := rightStep r.e114 h172 h189 h188 (by decide +kernel)
            have h201 : z 201 ∈ [0,539] := midStep r.e126 h188 h201 h200 (by decide +kernel)
            have h200 : z 200 ∈ [0,539] := rightStep r.e126 h188 h201 h200 (by decide +kernel)
            have h150 : z 150 ∈ [0] := rightStep r.e89 h134 h151 h150 (by decide +kernel)
            have h148 : z 148 ∈ [539] := leftStep r.e99 h148 h157 h156 (by decide +kernel)
            have h156 : z 156 ∈ [539] := rightStep r.e99 h148 h157 h156 (by decide +kernel)
            have h171 : z 171 ∈ [0,539] := leftStep r.e100 h171 h149 h170 (by decide +kernel)
            have h163 : z 163 ∈ [0] := midStep r.e101 h150 h163 h162 (by decide +kernel)
            have h162 : z 162 ∈ [0] := rightStep r.e101 h150 h163 h162 (by decide +kernel)
            have h161 : z 161 ∈ [1078] := midStep r.e107 h164 h161 h163 (by decide +kernel)
            have h168 : z 168 ∈ [478] := leftStep r.e108 h168 h162 h167 (by decide +kernel)
            have h177 : z 177 ∈ [0,478] := midStep r.e111 h168 h177 h176 (by decide +kernel)
            have h176 : z 176 ∈ [0,478] := rightStep r.e111 h168 h177 h176 (by decide +kernel)
            have h175 : z 175 ∈ [0,539] := midStep r.e113 h171 h175 h174 (by decide +kernel)
            have h174 : z 174 ∈ [0,539] := rightStep r.e113 h171 h175 h174 (by decide +kernel)
            have h178 : z 178 ∈ [478,539,1017] := leftStep r.e116 h178 h174 h177 (by decide +kernel)
            have h190 : z 190 ∈ [478,539,1017] := leftStep r.e118 h190 h176 h189 (by decide +kernel)
            have h149 : z 149 ∈ [539] := midStep r.e98 h147 h149 h148 (by decide +kernel)
            have h171 : z 171 ∈ [539] := leftStep r.e100 h171 h149 h170 (by decide +kernel)
            have h170 : z 170 ∈ [0] := rightStep r.e100 h171 h149 h170 (by decide +kernel)
            have h160 : z 160 ∈ [539] := rightStep r.e106 h161 h158 h160 (by decide +kernel)
            have h169 : z 169 ∈ [1078] := rightStep r.e110 h165 h170 h169 (by decide +kernel)
            have h173 : z 173 ∈ [539] := midStep r.e112 h169 h173 h172 (by decide +kernel)
            have h172 : z 172 ∈ [539] := rightStep r.e112 h169 h173 h172 (by decide +kernel)
            have h181 : z 181 ∈ [539] := leftStep r.e115 h181 h173 h180 (by decide +kernel)
            have h180 : z 180 ∈ [0] := rightStep r.e115 h181 h173 h180 (by decide +kernel)
            have h178 : z 178 ∈ [478,539] := leftStep r.e119 h178 h180 h179 (by decide +kernel)
            have h179 : z 179 ∈ [478,539] := rightStep r.e119 h178 h180 h179 (by decide +kernel)
            have h184 : z 184 ∈ [539,1017] := leftStep r.e121 h184 h181 h183 (by decide +kernel)
            have h183 : z 183 ∈ [0,478] := rightStep r.e121 h184 h181 h183 (by decide +kernel)
            have h159 : z 159 ∈ [0] := rightStep r.e105 h156 h160 h159 (by decide +kernel)
            have h185 : z 185 ∈ [539,1017,1078] := leftStep r.e117 h185 h175 h184 (by decide +kernel)
            rcases divide h174 with h174|h174
            · have h175 : z 175 ∈ [539] := midStep r.e113 h171 h175 h174 (by decide +kernel)
              have h178 : z 178 ∈ [478] := leftStep r.e116 h178 h174 h177 (by decide +kernel)
              have h177 : z 177 ∈ [478] := rightStep r.e116 h178 h174 h177 (by decide +kernel)
              have h185 : z 185 ∈ [1078] := leftStep r.e117 h185 h175 h184 (by decide +kernel)
              have h184 : z 184 ∈ [539] := rightStep r.e117 h185 h175 h184 (by decide +kernel)
              have h179 : z 179 ∈ [478] := rightStep r.e119 h178 h180 h179 (by decide +kernel)
              have h182 : z 182 ∈ [0,478] := rightStep r.e120 h179 h183 h182 (by decide +kernel)
              have h183 : z 183 ∈ [0] := rightStep r.e121 h184 h181 h183 (by decide +kernel)
              have h187 : z 187 ∈ [0,539] := midStep r.e123 h185 h187 h186 (by decide +kernel)
              have h186 : z 186 ∈ [539,1078] := rightStep r.e123 h185 h187 h186 (by decide +kernel)
              have h195 : z 195 ∈ [0,539] := midStep r.e124 h186 h195 h194 (by decide +kernel)
              have h194 : z 194 ∈ [0,539] := rightStep r.e124 h186 h195 h194 (by decide +kernel)
              have h198 : z 198 ∈ [0,539] := midStep r.e130 h194 h198 h197 (by decide +kernel)
              have h197 : z 197 ∈ [0,539] := rightStep r.e130 h194 h198 h197 (by decide +kernel)
              have h176 : z 176 ∈ [0] := rightStep r.e111 h168 h177 h176 (by decide +kernel)
              have h190 : z 190 ∈ [539] := leftStep r.e118 h190 h176 h189 (by decide +kernel)
              have h189 : z 189 ∈ [539] := rightStep r.e118 h190 h176 h189 (by decide +kernel)
              have h182 : z 182 ∈ [478] := rightStep r.e120 h179 h183 h182 (by decide +kernel)
              have h193 : z 193 ∈ [478] := leftStep r.e122 h193 h182 h192 (by decide +kernel)
              have h192 : z 192 ∈ [0] := rightStep r.e122 h193 h182 h192 (by decide +kernel)
              have h191 : z 191 ∈ [539] := rightStep r.e127 h190 h192 h191 (by decide +kernel)
              have h196 : z 196 ∈ [539] := leftStep r.e128 h196 h191 h195 (by decide +kernel)
              have h195 : z 195 ∈ [0] := rightStep r.e128 h196 h191 h195 (by decide +kernel)
              have h205 : z 205 ∈ [478] := leftStep r.e129 h205 h193 h204 (by decide +kernel)
              have h204 : z 204 ∈ [0] := rightStep r.e129 h205 h193 h204 (by decide +kernel)
              have h199 : z 199 ∈ [539,1078] := leftStep r.e131 h199 h196 h198 (by decide +kernel)
              have h202 : z 202 ∈ [1078,1617] := leftStep r.e132 h202 h199 h201 (by decide +kernel)
              have h206 : z 206 ∈ [478,1017] := leftStep r.e133 h206 h200 h205 (by decide +kernel)
              have h202 : z 202 ∈ [1078] := leftStep r.e134 h202 h204 h203 (by decide +kernel)
              have h203 : z 203 ∈ [1078] := rightStep r.e134 h202 h204 h203 (by decide +kernel)
              have h208 : z 208 ∈ [0,539] := midStep r.e135 h203 h208 h207 (by decide +kernel)
              have h207 : z 207 ∈ [539,1078] := rightStep r.e135 h203 h208 h207 (by decide +kernel)
              have h211 : z 211 ∈ [0,539] := midStep r.e137 h207 h211 h210 (by decide +kernel)
              have h210 : z 210 ∈ [0,539] := rightStep r.e137 h207 h211 h210 (by decide +kernel)
              have h219 : z 219 ∈ [0,539] := midStep r.e139 h210 h219 h218 (by decide +kernel)
              have h218 : z 218 ∈ [0,539] := rightStep r.e139 h210 h219 h218 (by decide +kernel)
              have h188 : z 188 ∈ [0] := rightStep r.e114 h172 h189 h188 (by decide +kernel)
              have h186 : z 186 ∈ [539] := leftStep r.e124 h186 h195 h194 (by decide +kernel)
              have h194 : z 194 ∈ [539] := rightStep r.e124 h186 h195 h194 (by decide +kernel)
              have h209 : z 209 ∈ [0,539] := leftStep r.e125 h209 h187 h208 (by decide +kernel)
              have h201 : z 201 ∈ [0] := midStep r.e126 h188 h201 h200 (by decide +kernel)
              have h200 : z 200 ∈ [0] := rightStep r.e126 h188 h201 h200 (by decide +kernel)
              have h199 : z 199 ∈ [1078] := midStep r.e132 h202 h199 h201 (by decide +kernel)
              have h206 : z 206 ∈ [478] := leftStep r.e133 h206 h200 h205 (by decide +kernel)
              have h213 : z 213 ∈ [0,478] := midStep r.e136 h206 h213 h212 (by decide +kernel)
              have h212 : z 212 ∈ [0,478] := rightStep r.e136 h206 h213 h212 (by decide +kernel)
              have h215 : z 215 ∈ [0,539] := midStep r.e138 h209 h215 h214 (by decide +kernel)
              have h214 : z 214 ∈ [0,539] := rightStep r.e138 h209 h215 h214 (by decide +kernel)
              have h187 : z 187 ∈ [539] := midStep r.e123 h185 h187 h186 (by decide +kernel)
              have h209 : z 209 ∈ [539] := leftStep r.e125 h209 h187 h208 (by decide +kernel)
              have h208 : z 208 ∈ [0] := rightStep r.e125 h209 h187 h208 (by decide +kernel)
              have h198 : z 198 ∈ [539] := rightStep r.e131 h199 h196 h198 (by decide +kernel)
              have h207 : z 207 ∈ [1078] := rightStep r.e135 h203 h208 h207 (by decide +kernel)
              have h211 : z 211 ∈ [539] := midStep r.e137 h207 h211 h210 (by decide +kernel)
              have h210 : z 210 ∈ [539] := rightStep r.e137 h207 h211 h210 (by decide +kernel)
              have h225 : z 225 ∈ [1078,1556] := leftStep r.e140 h225 h211 h224 (by decide +kernel)
              have h224 : z 224 ∈ [539,1017] := rightStep r.e140 h225 h211 h224 (by decide +kernel)
              have h223 : z 223 ∈ [478,539,1017] := rightStep r.e143 h224 h214 h223 (by decide +kernel)
              have h226 : z 226 ∈ [1078,1556,1617] := leftStep r.e146 h226 h218 h225 (by decide +kernel)
              have h197 : z 197 ∈ [0] := rightStep r.e130 h194 h198 h197 (by decide +kernel)
              rcases divide h212 with h212|h212
              · have h213 : z 213 ∈ [478] := midStep r.e136 h206 h213 h212 (by decide +kernel)
                have h216 : z 216 ∈ [0,539] := leftStep r.e141 h216 h212 h215 (by decide +kernel)
                have h220 : z 220 ∈ [478] := leftStep r.e142 h220 h213 h219 (by decide +kernel)
                have h219 : z 219 ∈ [0] := rightStep r.e142 h220 h213 h219 (by decide +kernel)
                have h217 : z 217 ∈ [0,539] := midStep r.e144 h216 h217 h227 (by decide +kernel)
                have h222 : z 222 ∈ [0,539] := midStep r.e145 h217 h222 h221 (by decide +kernel)
                have h221 : z 221 ∈ [0,539] := rightStep r.e145 h217 h222 h221 (by decide +kernel)
                have h223 : z 223 ∈ [478,1017] := leftStep r.e147 h223 h220 h222 (by decide +kernel)
                have h218 : z 218 ∈ [539] := rightStep r.e139 h210 h219 h218 (by decide +kernel)
                have h224 : z 224 ∈ [1017] := leftStep r.e143 h224 h214 h223 (by decide +kernel)
                have h226 : z 226 ∈ [1617] := leftStep r.e146 h226 h218 h225 (by decide +kernel)
                have h225 : z 225 ∈ [1078] := rightStep r.e146 h226 h218 h225 (by decide +kernel)
                exact clash r.e140 h225 h211 h224 (by decide +kernel)
              · have h213 : z 213 ∈ [0] := midStep r.e136 h206 h213 h212 (by decide +kernel)
                have h216 : z 216 ∈ [478] := leftStep r.e141 h216 h212 h215 (by decide +kernel)
                have h215 : z 215 ∈ [0] := rightStep r.e141 h216 h212 h215 (by decide +kernel)
                have h220 : z 220 ∈ [0,539] := leftStep r.e142 h220 h213 h219 (by decide +kernel)
                have h217 : z 217 ∈ [478] := midStep r.e144 h216 h217 h227 (by decide +kernel)
                have h222 : z 222 ∈ [0,478] := midStep r.e145 h217 h222 h221 (by decide +kernel)
                have h221 : z 221 ∈ [0,478] := rightStep r.e145 h217 h222 h221 (by decide +kernel)
                have h214 : z 214 ∈ [539] := rightStep r.e138 h209 h215 h214 (by decide +kernel)
                have h224 : z 224 ∈ [1017] := leftStep r.e143 h224 h214 h223 (by decide +kernel)
                have h223 : z 223 ∈ [478] := rightStep r.e143 h224 h214 h223 (by decide +kernel)
                have h220 : z 220 ∈ [0] := midStep r.e147 h223 h220 h222 (by decide +kernel)
                have h222 : z 222 ∈ [478] := rightStep r.e147 h223 h220 h222 (by decide +kernel)
                have h225 : z 225 ∈ [1556] := leftStep r.e140 h225 h211 h224 (by decide +kernel)
                have h219 : z 219 ∈ [0] := rightStep r.e142 h220 h213 h219 (by decide +kernel)
                have h221 : z 221 ∈ [0] := rightStep r.e145 h217 h222 h221 (by decide +kernel)
                have h226 : z 226 ∈ [1556] := leftStep r.e146 h226 h218 h225 (by decide +kernel)
                have h218 : z 218 ∈ [0] := midStep r.e146 h226 h218 h225 (by decide +kernel)
                exact clash r.e139 h210 h219 h218 (by decide +kernel)
            · have h175 : z 175 ∈ [0] := midStep r.e113 h171 h175 h174 (by decide +kernel)
              have h178 : z 178 ∈ [539] := leftStep r.e116 h178 h174 h177 (by decide +kernel)
              have h177 : z 177 ∈ [0] := rightStep r.e116 h178 h174 h177 (by decide +kernel)
              have h185 : z 185 ∈ [539,1017] := leftStep r.e117 h185 h175 h184 (by decide +kernel)
              have h179 : z 179 ∈ [539] := rightStep r.e119 h178 h180 h179 (by decide +kernel)
              have h183 : z 183 ∈ [0] := midStep r.e120 h179 h183 h182 (by decide +kernel)
              have h182 : z 182 ∈ [539] := rightStep r.e120 h179 h183 h182 (by decide +kernel)
              have h184 : z 184 ∈ [539] := leftStep r.e121 h184 h181 h183 (by decide +kernel)
              have h193 : z 193 ∈ [539] := leftStep r.e122 h193 h182 h192 (by decide +kernel)
              have h192 : z 192 ∈ [0] := rightStep r.e122 h193 h182 h192 (by decide +kernel)
              have h186 : z 186 ∈ [478,539,1017] := rightStep r.e123 h185 h187 h186 (by decide +kernel)
              have h190 : z 190 ∈ [478,539] := leftStep r.e127 h190 h192 h191 (by decide +kernel)
              have h191 : z 191 ∈ [478,539] := rightStep r.e127 h190 h192 h191 (by decide +kernel)
              have h196 : z 196 ∈ [478,539,1017] := leftStep r.e128 h196 h191 h195 (by decide +kernel)
              have h205 : z 205 ∈ [539] := leftStep r.e129 h205 h193 h204 (by decide +kernel)
              have h204 : z 204 ∈ [0] := rightStep r.e129 h205 h193 h204 (by decide +kernel)
              have h206 : z 206 ∈ [539] := leftStep r.e133 h206 h200 h205 (by decide +kernel)
              have h200 : z 200 ∈ [0] := midStep r.e133 h206 h200 h205 (by decide +kernel)
              have h202 : z 202 ∈ [1017,1078] := leftStep r.e134 h202 h204 h203 (by decide +kernel)
              have h203 : z 203 ∈ [1017,1078] := rightStep r.e134 h202 h204 h203 (by decide +kernel)
              have h213 : z 213 ∈ [0,539] := midStep r.e136 h206 h213 h212 (by decide +kernel)
              have h212 : z 212 ∈ [0,539] := rightStep r.e136 h206 h213 h212 (by decide +kernel)
              have h176 : z 176 ∈ [478] := rightStep r.e111 h168 h177 h176 (by decide +kernel)
              have h185 : z 185 ∈ [539] := leftStep r.e117 h185 h175 h184 (by decide +kernel)
              have h190 : z 190 ∈ [478] := leftStep r.e118 h190 h176 h189 (by decide +kernel)
              have h189 : z 189 ∈ [0] := rightStep r.e118 h190 h176 h189 (by decide +kernel)
              have h187 : z 187 ∈ [0] := midStep r.e123 h185 h187 h186 (by decide +kernel)
              have h186 : z 186 ∈ [539] := rightStep r.e123 h185 h187 h186 (by decide +kernel)
              have h195 : z 195 ∈ [0,539] := midStep r.e124 h186 h195 h194 (by decide +kernel)
              have h194 : z 194 ∈ [0,539] := rightStep r.e124 h186 h195 h194 (by decide +kernel)
              have h209 : z 209 ∈ [0,478,539] := leftStep r.e125 h209 h187 h208 (by decide +kernel)
              have h191 : z 191 ∈ [478] := rightStep r.e127 h190 h192 h191 (by decide +kernel)
              have h196 : z 196 ∈ [478,1017] := leftStep r.e128 h196 h191 h195 (by decide +kernel)
              have h198 : z 198 ∈ [0,539] := midStep r.e130 h194 h198 h197 (by decide +kernel)
              have h197 : z 197 ∈ [0,539] := rightStep r.e130 h194 h198 h197 (by decide +kernel)
              have h199 : z 199 ∈ [1017,1556] := leftStep r.e131 h199 h196 h198 (by decide +kernel)
              have h202 : z 202 ∈ [1017] := leftStep r.e132 h202 h199 h201 (by decide +kernel)
              have h199 : z 199 ∈ [1017] := midStep r.e132 h202 h199 h201 (by decide +kernel)
              have h201 : z 201 ∈ [0] := rightStep r.e132 h202 h199 h201 (by decide +kernel)
              have h203 : z 203 ∈ [1017] := rightStep r.e134 h202 h204 h203 (by decide +kernel)
              have h207 : z 207 ∈ [478,539,1017] := rightStep r.e135 h203 h208 h207 (by decide +kernel)
              have h188 : z 188 ∈ [539] := rightStep r.e114 h172 h189 h188 (by decide +kernel)
              exact clash r.e126 h188 h201 h200 (by decide +kernel)
          · have h137 : z 137 ∈ [0] := midStep r.e88 h133 h137 h136 (by decide +kernel)
            have h140 : z 140 ∈ [539] := leftStep r.e91 h140 h136 h139 (by decide +kernel)
            have h139 : z 139 ∈ [0] := rightStep r.e91 h140 h136 h139 (by decide +kernel)
            have h147 : z 147 ∈ [539,1017] := leftStep r.e92 h147 h137 h146 (by decide +kernel)
            have h141 : z 141 ∈ [539] := rightStep r.e94 h140 h142 h141 (by decide +kernel)
            have h145 : z 145 ∈ [0] := midStep r.e95 h141 h145 h144 (by decide +kernel)
            have h144 : z 144 ∈ [539] := rightStep r.e95 h141 h145 h144 (by decide +kernel)
            have h146 : z 146 ∈ [539] := leftStep r.e96 h146 h143 h145 (by decide +kernel)
            have h155 : z 155 ∈ [539] := leftStep r.e97 h155 h144 h154 (by decide +kernel)
            have h154 : z 154 ∈ [0] := rightStep r.e97 h155 h144 h154 (by decide +kernel)
            have h148 : z 148 ∈ [478,539,1017] := rightStep r.e98 h147 h149 h148 (by decide +kernel)
            have h152 : z 152 ∈ [478,539] := leftStep r.e102 h152 h154 h153 (by decide +kernel)
            have h153 : z 153 ∈ [478,539] := rightStep r.e102 h152 h154 h153 (by decide +kernel)
            have h158 : z 158 ∈ [478,539,1017] := leftStep r.e103 h158 h153 h157 (by decide +kernel)
            have h167 : z 167 ∈ [539] := leftStep r.e104 h167 h155 h166 (by decide +kernel)
            have h166 : z 166 ∈ [0] := rightStep r.e104 h167 h155 h166 (by decide +kernel)
            have h168 : z 168 ∈ [539] := leftStep r.e108 h168 h162 h167 (by decide +kernel)
            have h162 : z 162 ∈ [0] := midStep r.e108 h168 h162 h167 (by decide +kernel)
            have h164 : z 164 ∈ [1017,1078] := leftStep r.e109 h164 h166 h165 (by decide +kernel)
            have h165 : z 165 ∈ [1017,1078] := rightStep r.e109 h164 h166 h165 (by decide +kernel)
            have h177 : z 177 ∈ [0,539] := midStep r.e111 h168 h177 h176 (by decide +kernel)
            have h176 : z 176 ∈ [0,539] := rightStep r.e111 h168 h177 h176 (by decide +kernel)
            have h138 : z 138 ∈ [478] := rightStep r.e86 h130 h139 h138 (by decide +kernel)
            have h147 : z 147 ∈ [539] := leftStep r.e92 h147 h137 h146 (by decide +kernel)
            have h152 : z 152 ∈ [478] := leftStep r.e93 h152 h138 h151 (by decide +kernel)
            have h151 : z 151 ∈ [0] := rightStep r.e93 h152 h138 h151 (by decide +kernel)
            have h149 : z 149 ∈ [0] := midStep r.e98 h147 h149 h148 (by decide +kernel)
            have h148 : z 148 ∈ [539] := rightStep r.e98 h147 h149 h148 (by decide +kernel)
            have h157 : z 157 ∈ [0,539] := midStep r.e99 h148 h157 h156 (by decide +kernel)
            have h156 : z 156 ∈ [0,539] := rightStep r.e99 h148 h157 h156 (by decide +kernel)
            have h171 : z 171 ∈ [0,478,539] := leftStep r.e100 h171 h149 h170 (by decide +kernel)
            have h153 : z 153 ∈ [478] := rightStep r.e102 h152 h154 h153 (by decide +kernel)
            have h158 : z 158 ∈ [478,1017] := leftStep r.e103 h158 h153 h157 (by decide +kernel)
            have h160 : z 160 ∈ [0,539] := midStep r.e105 h156 h160 h159 (by decide +kernel)
            have h159 : z 159 ∈ [0,539] := rightStep r.e105 h156 h160 h159 (by decide +kernel)
            have h161 : z 161 ∈ [1017,1556] := leftStep r.e106 h161 h158 h160 (by decide +kernel)
            have h164 : z 164 ∈ [1017] := leftStep r.e107 h164 h161 h163 (by decide +kernel)
            have h161 : z 161 ∈ [1017] := midStep r.e107 h164 h161 h163 (by decide +kernel)
            have h163 : z 163 ∈ [0] := rightStep r.e107 h164 h161 h163 (by decide +kernel)
            have h165 : z 165 ∈ [1017] := rightStep r.e109 h164 h166 h165 (by decide +kernel)
            have h169 : z 169 ∈ [478,539,1017] := rightStep r.e110 h165 h170 h169 (by decide +kernel)
            have h150 : z 150 ∈ [539] := rightStep r.e89 h134 h151 h150 (by decide +kernel)
            exact clash r.e101 h150 h163 h162 (by decide +kernel)
        · have h99 : z 99 ∈ [0] := midStep r.e63 h95 h99 h98 (by decide +kernel)
          have h102 : z 102 ∈ [539] := leftStep r.e66 h102 h98 h101 (by decide +kernel)
          have h101 : z 101 ∈ [0] := rightStep r.e66 h102 h98 h101 (by decide +kernel)
          have h109 : z 109 ∈ [539,1017] := leftStep r.e67 h109 h99 h108 (by decide +kernel)
          have h103 : z 103 ∈ [539] := rightStep r.e69 h102 h104 h103 (by decide +kernel)
          have h107 : z 107 ∈ [0] := midStep r.e70 h103 h107 h106 (by decide +kernel)
          have h106 : z 106 ∈ [539] := rightStep r.e70 h103 h107 h106 (by decide +kernel)
          have h108 : z 108 ∈ [539] := leftStep r.e71 h108 h105 h107 (by decide +kernel)
          have h117 : z 117 ∈ [539] := leftStep r.e72 h117 h106 h116 (by decide +kernel)
          have h116 : z 116 ∈ [0] := rightStep r.e72 h117 h106 h116 (by decide +kernel)
          have h110 : z 110 ∈ [478,539,1017] := rightStep r.e73 h109 h111 h110 (by decide +kernel)
          have h114 : z 114 ∈ [478,539] := leftStep r.e77 h114 h116 h115 (by decide +kernel)
          have h115 : z 115 ∈ [478,539] := rightStep r.e77 h114 h116 h115 (by decide +kernel)
          have h120 : z 120 ∈ [478,539,1017] := leftStep r.e78 h120 h115 h119 (by decide +kernel)
          have h129 : z 129 ∈ [539] := leftStep r.e79 h129 h117 h128 (by decide +kernel)
          have h128 : z 128 ∈ [0] := rightStep r.e79 h129 h117 h128 (by decide +kernel)
          have h130 : z 130 ∈ [539] := leftStep r.e83 h130 h124 h129 (by decide +kernel)
          have h124 : z 124 ∈ [0] := midStep r.e83 h130 h124 h129 (by decide +kernel)
          have h126 : z 126 ∈ [1017,1078] := leftStep r.e84 h126 h128 h127 (by decide +kernel)
          have h127 : z 127 ∈ [1017,1078] := rightStep r.e84 h126 h128 h127 (by decide +kernel)
          have h139 : z 139 ∈ [0,539] := midStep r.e86 h130 h139 h138 (by decide +kernel)
          have h138 : z 138 ∈ [0,539] := rightStep r.e86 h130 h139 h138 (by decide +kernel)
          have h100 : z 100 ∈ [478] := rightStep r.e61 h92 h101 h100 (by decide +kernel)
          have h109 : z 109 ∈ [539] := leftStep r.e67 h109 h99 h108 (by decide +kernel)
          have h114 : z 114 ∈ [478] := leftStep r.e68 h114 h100 h113 (by decide +kernel)
          have h113 : z 113 ∈ [0] := rightStep r.e68 h114 h100 h113 (by decide +kernel)
          have h111 : z 111 ∈ [0] := midStep r.e73 h109 h111 h110 (by decide +kernel)
          have h110 : z 110 ∈ [539] := rightStep r.e73 h109 h111 h110 (by decide +kernel)
          have h119 : z 119 ∈ [0,539] := midStep r.e74 h110 h119 h118 (by decide +kernel)
          have h118 : z 118 ∈ [0,539] := rightStep r.e74 h110 h119 h118 (by decide +kernel)
          have h133 : z 133 ∈ [0,478,539] := leftStep r.e75 h133 h111 h132 (by decide +kernel)
          have h115 : z 115 ∈ [478] := rightStep r.e77 h114 h116 h115 (by decide +kernel)
          have h120 : z 120 ∈ [478,1017] := leftStep r.e78 h120 h115 h119 (by decide +kernel)
          have h122 : z 122 ∈ [0,539] := midStep r.e80 h118 h122 h121 (by decide +kernel)
          have h121 : z 121 ∈ [0,539] := rightStep r.e80 h118 h122 h121 (by decide +kernel)
          have h123 : z 123 ∈ [1017,1556] := leftStep r.e81 h123 h120 h122 (by decide +kernel)
          have h126 : z 126 ∈ [1017] := leftStep r.e82 h126 h123 h125 (by decide +kernel)
          have h123 : z 123 ∈ [1017] := midStep r.e82 h126 h123 h125 (by decide +kernel)
          have h125 : z 125 ∈ [0] := rightStep r.e82 h126 h123 h125 (by decide +kernel)
          have h127 : z 127 ∈ [1017] := rightStep r.e84 h126 h128 h127 (by decide +kernel)
          have h131 : z 131 ∈ [478,539,1017] := rightStep r.e85 h127 h132 h131 (by decide +kernel)
          have h112 : z 112 ∈ [539] := rightStep r.e64 h96 h113 h112 (by decide +kernel)
          exact clash r.e76 h112 h125 h124 (by decide +kernel)
      · have h61 : z 61 ∈ [0] := midStep r.e38 h57 h61 h60 (by decide +kernel)
        have h64 : z 64 ∈ [539] := leftStep r.e41 h64 h60 h63 (by decide +kernel)
        have h63 : z 63 ∈ [0] := rightStep r.e41 h64 h60 h63 (by decide +kernel)
        have h71 : z 71 ∈ [539,1017] := leftStep r.e42 h71 h61 h70 (by decide +kernel)
        have h65 : z 65 ∈ [539] := rightStep r.e44 h64 h66 h65 (by decide +kernel)
        have h69 : z 69 ∈ [0] := midStep r.e45 h65 h69 h68 (by decide +kernel)
        have h68 : z 68 ∈ [539] := rightStep r.e45 h65 h69 h68 (by decide +kernel)
        have h70 : z 70 ∈ [539] := leftStep r.e46 h70 h67 h69 (by decide +kernel)
        have h79 : z 79 ∈ [539] := leftStep r.e47 h79 h68 h78 (by decide +kernel)
        have h78 : z 78 ∈ [0] := rightStep r.e47 h79 h68 h78 (by decide +kernel)
        have h72 : z 72 ∈ [478,539,1017] := rightStep r.e48 h71 h73 h72 (by decide +kernel)
        have h76 : z 76 ∈ [478,539] := leftStep r.e52 h76 h78 h77 (by decide +kernel)
        have h77 : z 77 ∈ [478,539] := rightStep r.e52 h76 h78 h77 (by decide +kernel)
        have h82 : z 82 ∈ [478,539,1017] := leftStep r.e53 h82 h77 h81 (by decide +kernel)
        have h91 : z 91 ∈ [539] := leftStep r.e54 h91 h79 h90 (by decide +kernel)
        have h90 : z 90 ∈ [0] := rightStep r.e54 h91 h79 h90 (by decide +kernel)
        have h92 : z 92 ∈ [539] := leftStep r.e58 h92 h86 h91 (by decide +kernel)
        have h86 : z 86 ∈ [0] := midStep r.e58 h92 h86 h91 (by decide +kernel)
        have h88 : z 88 ∈ [1017,1078] := leftStep r.e59 h88 h90 h89 (by decide +kernel)
        have h89 : z 89 ∈ [1017,1078] := rightStep r.e59 h88 h90 h89 (by decide +kernel)
        have h101 : z 101 ∈ [0,539] := midStep r.e61 h92 h101 h100 (by decide +kernel)
        have h100 : z 100 ∈ [0,539] := rightStep r.e61 h92 h101 h100 (by decide +kernel)
        have h62 : z 62 ∈ [478] := rightStep r.e36 h54 h63 h62 (by decide +kernel)
        have h71 : z 71 ∈ [539] := leftStep r.e42 h71 h61 h70 (by decide +kernel)
        have h76 : z 76 ∈ [478] := leftStep r.e43 h76 h62 h75 (by decide +kernel)
        have h75 : z 75 ∈ [0] := rightStep r.e43 h76 h62 h75 (by decide +kernel)
        have h73 : z 73 ∈ [0] := midStep r.e48 h71 h73 h72 (by decide +kernel)
        have h72 : z 72 ∈ [539] := rightStep r.e48 h71 h73 h72 (by decide +kernel)
        have h81 : z 81 ∈ [0,539] := midStep r.e49 h72 h81 h80 (by decide +kernel)
        have h80 : z 80 ∈ [0,539] := rightStep r.e49 h72 h81 h80 (by decide +kernel)
        have h95 : z 95 ∈ [0,478,539] := leftStep r.e50 h95 h73 h94 (by decide +kernel)
        have h77 : z 77 ∈ [478] := rightStep r.e52 h76 h78 h77 (by decide +kernel)
        have h82 : z 82 ∈ [478,1017] := leftStep r.e53 h82 h77 h81 (by decide +kernel)
        have h84 : z 84 ∈ [0,539] := midStep r.e55 h80 h84 h83 (by decide +kernel)
        have h83 : z 83 ∈ [0,539] := rightStep r.e55 h80 h84 h83 (by decide +kernel)
        have h85 : z 85 ∈ [1017,1556] := leftStep r.e56 h85 h82 h84 (by decide +kernel)
        have h88 : z 88 ∈ [1017] := leftStep r.e57 h88 h85 h87 (by decide +kernel)
        have h85 : z 85 ∈ [1017] := midStep r.e57 h88 h85 h87 (by decide +kernel)
        have h87 : z 87 ∈ [0] := rightStep r.e57 h88 h85 h87 (by decide +kernel)
        have h89 : z 89 ∈ [1017] := rightStep r.e59 h88 h90 h89 (by decide +kernel)
        have h93 : z 93 ∈ [478,539,1017] := rightStep r.e60 h89 h94 h93 (by decide +kernel)
        have h74 : z 74 ∈ [539] := rightStep r.e39 h58 h75 h74 (by decide +kernel)
        exact clash r.e51 h74 h87 h86 (by decide +kernel)
    · have h23 : z 23 ∈ [0] := midStep r.e15 h21 h23 h22 (by decide +kernel)
      have h26 : z 26 ∈ [539] := leftStep r.e16 h26 h22 h25 (by decide +kernel)
      have h25 : z 25 ∈ [0] := rightStep r.e16 h26 h22 h25 (by decide +kernel)
      have h33 : z 33 ∈ [539,1017] := leftStep r.e17 h33 h23 h32 (by decide +kernel)
      have h27 : z 27 ∈ [539] := rightStep r.e19 h26 h28 h27 (by decide +kernel)
      have h31 : z 31 ∈ [0] := midStep r.e20 h27 h31 h30 (by decide +kernel)
      have h30 : z 30 ∈ [539] := rightStep r.e20 h27 h31 h30 (by decide +kernel)
      have h32 : z 32 ∈ [539] := leftStep r.e21 h32 h29 h31 (by decide +kernel)
      have h41 : z 41 ∈ [539] := leftStep r.e22 h41 h30 h40 (by decide +kernel)
      have h40 : z 40 ∈ [0] := rightStep r.e22 h41 h30 h40 (by decide +kernel)
      have h34 : z 34 ∈ [478,539,1017] := rightStep r.e23 h33 h35 h34 (by decide +kernel)
      have h38 : z 38 ∈ [478,539] := leftStep r.e27 h38 h40 h39 (by decide +kernel)
      have h39 : z 39 ∈ [478,539] := rightStep r.e27 h38 h40 h39 (by decide +kernel)
      have h44 : z 44 ∈ [478,539,1017] := leftStep r.e28 h44 h39 h43 (by decide +kernel)
      have h53 : z 53 ∈ [539] := leftStep r.e29 h53 h41 h52 (by decide +kernel)
      have h52 : z 52 ∈ [0] := rightStep r.e29 h53 h41 h52 (by decide +kernel)
      have h54 : z 54 ∈ [539] := leftStep r.e33 h54 h48 h53 (by decide +kernel)
      have h48 : z 48 ∈ [0] := midStep r.e33 h54 h48 h53 (by decide +kernel)
      have h50 : z 50 ∈ [1017,1078] := leftStep r.e34 h50 h52 h51 (by decide +kernel)
      have h51 : z 51 ∈ [1017,1078] := rightStep r.e34 h50 h52 h51 (by decide +kernel)
      have h63 : z 63 ∈ [0,539] := midStep r.e36 h54 h63 h62 (by decide +kernel)
      have h62 : z 62 ∈ [0,539] := rightStep r.e36 h54 h63 h62 (by decide +kernel)
      have h24 : z 24 ∈ [478] := rightStep r.e12 h17 h25 h24 (by decide +kernel)
      have h33 : z 33 ∈ [539] := leftStep r.e17 h33 h23 h32 (by decide +kernel)
      have h38 : z 38 ∈ [478] := leftStep r.e18 h38 h24 h37 (by decide +kernel)
      have h37 : z 37 ∈ [0] := rightStep r.e18 h38 h24 h37 (by decide +kernel)
      have h35 : z 35 ∈ [0] := midStep r.e23 h33 h35 h34 (by decide +kernel)
      have h34 : z 34 ∈ [539] := rightStep r.e23 h33 h35 h34 (by decide +kernel)
      have h43 : z 43 ∈ [0,539] := midStep r.e24 h34 h43 h42 (by decide +kernel)
      have h42 : z 42 ∈ [0,539] := rightStep r.e24 h34 h43 h42 (by decide +kernel)
      have h57 : z 57 ∈ [0,478,539] := leftStep r.e25 h57 h35 h56 (by decide +kernel)
      have h39 : z 39 ∈ [478] := rightStep r.e27 h38 h40 h39 (by decide +kernel)
      have h44 : z 44 ∈ [478,1017] := leftStep r.e28 h44 h39 h43 (by decide +kernel)
      have h46 : z 46 ∈ [0,539] := midStep r.e30 h42 h46 h45 (by decide +kernel)
      have h45 : z 45 ∈ [0,539] := rightStep r.e30 h42 h46 h45 (by decide +kernel)
      have h47 : z 47 ∈ [1017,1556] := leftStep r.e31 h47 h44 h46 (by decide +kernel)
      have h50 : z 50 ∈ [1017] := leftStep r.e32 h50 h47 h49 (by decide +kernel)
      have h47 : z 47 ∈ [1017] := midStep r.e32 h50 h47 h49 (by decide +kernel)
      have h49 : z 49 ∈ [0] := rightStep r.e32 h50 h47 h49 (by decide +kernel)
      have h51 : z 51 ∈ [1017] := rightStep r.e34 h50 h52 h51 (by decide +kernel)
      have h55 : z 55 ∈ [478,539,1017] := rightStep r.e35 h51 h56 h55 (by decide +kernel)
      have h36 : z 36 ∈ [539] := rightStep r.e14 h19 h37 h36 (by decide +kernel)
      exact clash r.e26 h36 h49 h48 (by decide +kernel)

theorem extract (p : Routes) (h : Below p) (hc : y p 0 = 539) :
    Rules (y p) := by
  refine ⟨screen p h,hc,
  ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
  ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
  ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
  ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
  ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
  ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
  ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
  ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
  ?_,?_,?_,?_,?_,?_,?_⟩
  · apply outer p 1; decide +kernel
  · apply outer p 2; decide +kernel
  · apply outer p 3; decide +kernel
  · apply join p 141; decide +kernel
  · apply join p 143; decide +kernel
  · apply join p 148; decide +kernel
  · apply join p 146; decide +kernel
  · apply join p 145; decide +kernel
  · apply join p 142; decide +kernel
  · apply join p 136; decide +kernel
  · apply join p 140; decide +kernel
  · apply join p 147; decide +kernel
  · apply join p 138; decide +kernel
  · apply join p 131; decide +kernel
  · apply join p 144; decide +kernel
  · apply join p 135; decide +kernel
  · apply join p 139; decide +kernel
  · apply join p 125; decide +kernel
  · apply join p 137; decide +kernel
  · apply join p 134; decide +kernel
  · apply join p 129; decide +kernel
  · apply join p 124; decide +kernel
  · apply join p 133; decide +kernel
  · apply join p 132; decide +kernel
  · apply join p 130; decide +kernel
  · apply join p 114; decide +kernel
  · apply join p 128; decide +kernel
  · apply join p 127; decide +kernel
  · apply join p 116; decide +kernel
  · apply join p 120; decide +kernel
  · apply join p 123; decide +kernel
  · apply join p 122; decide +kernel
  · apply join p 113; decide +kernel
  · apply join p 126; decide +kernel
  · apply join p 121; decide +kernel
  · apply join p 119; decide +kernel
  · apply join p 112; decide +kernel
  · apply join p 118; decide +kernel
  · apply join p 117; decide +kernel
  · apply join p 111; decide +kernel
  · apply join p 107; decide +kernel
  · apply join p 115; decide +kernel
  · apply join p 100; decide +kernel
  · apply join p 106; decide +kernel
  · apply join p 110; decide +kernel
  · apply join p 104; decide +kernel
  · apply join p 99; decide +kernel
  · apply join p 109; decide +kernel
  · apply join p 108; decide +kernel
  · apply join p 105; decide +kernel
  · apply join p 89; decide +kernel
  · apply join p 103; decide +kernel
  · apply join p 102; decide +kernel
  · apply join p 91; decide +kernel
  · apply join p 95; decide +kernel
  · apply join p 98; decide +kernel
  · apply join p 97; decide +kernel
  · apply join p 88; decide +kernel
  · apply join p 101; decide +kernel
  · apply join p 96; decide +kernel
  · apply join p 94; decide +kernel
  · apply join p 87; decide +kernel
  · apply join p 93; decide +kernel
  · apply join p 92; decide +kernel
  · apply join p 86; decide +kernel
  · apply join p 82; decide +kernel
  · apply join p 90; decide +kernel
  · apply join p 75; decide +kernel
  · apply join p 81; decide +kernel
  · apply join p 85; decide +kernel
  · apply join p 79; decide +kernel
  · apply join p 74; decide +kernel
  · apply join p 84; decide +kernel
  · apply join p 83; decide +kernel
  · apply join p 80; decide +kernel
  · apply join p 64; decide +kernel
  · apply join p 78; decide +kernel
  · apply join p 77; decide +kernel
  · apply join p 66; decide +kernel
  · apply join p 70; decide +kernel
  · apply join p 73; decide +kernel
  · apply join p 72; decide +kernel
  · apply join p 63; decide +kernel
  · apply join p 76; decide +kernel
  · apply join p 71; decide +kernel
  · apply join p 69; decide +kernel
  · apply join p 62; decide +kernel
  · apply join p 68; decide +kernel
  · apply join p 67; decide +kernel
  · apply join p 61; decide +kernel
  · apply join p 57; decide +kernel
  · apply join p 65; decide +kernel
  · apply join p 50; decide +kernel
  · apply join p 56; decide +kernel
  · apply join p 60; decide +kernel
  · apply join p 54; decide +kernel
  · apply join p 49; decide +kernel
  · apply join p 59; decide +kernel
  · apply join p 58; decide +kernel
  · apply join p 55; decide +kernel
  · apply join p 39; decide +kernel
  · apply join p 53; decide +kernel
  · apply join p 52; decide +kernel
  · apply join p 41; decide +kernel
  · apply join p 45; decide +kernel
  · apply join p 48; decide +kernel
  · apply join p 47; decide +kernel
  · apply join p 38; decide +kernel
  · apply join p 51; decide +kernel
  · apply join p 46; decide +kernel
  · apply join p 44; decide +kernel
  · apply join p 37; decide +kernel
  · apply join p 43; decide +kernel
  · apply join p 42; decide +kernel
  · apply join p 36; decide +kernel
  · apply join p 32; decide +kernel
  · apply join p 40; decide +kernel
  · apply join p 25; decide +kernel
  · apply join p 31; decide +kernel
  · apply join p 35; decide +kernel
  · apply join p 29; decide +kernel
  · apply join p 24; decide +kernel
  · apply join p 34; decide +kernel
  · apply join p 33; decide +kernel
  · apply join p 30; decide +kernel
  · apply join p 14; decide +kernel
  · apply join p 28; decide +kernel
  · apply join p 27; decide +kernel
  · apply join p 16; decide +kernel
  · apply join p 20; decide +kernel
  · apply join p 23; decide +kernel
  · apply join p 22; decide +kernel
  · apply join p 13; decide +kernel
  · apply join p 26; decide +kernel
  · apply join p 21; decide +kernel
  · apply join p 19; decide +kernel
  · apply join p 12; decide +kernel
  · apply join p 18; decide +kernel
  · apply join p 17; decide +kernel
  · apply join p 11; decide +kernel
  · apply join p 7; decide +kernel
  · apply join p 15; decide +kernel
  · apply join p 6; decide +kernel
  · apply join p 2; decide +kernel
  · apply join p 10; decide +kernel
  · apply join p 5; decide +kernel
  · apply join p 3; decide +kernel
  · apply straight p 9; decide +kernel
  · apply join p 8; decide +kernel
  · apply join p 1; decide +kernel
  · apply join p 4; decide +kernel

end Msverify.Six.Large
