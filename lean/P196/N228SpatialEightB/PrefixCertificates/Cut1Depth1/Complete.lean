import P196.N228SpatialEightB.PrefixCertificates.Cut1Depth1.Rows00
import P196.N228SpatialEightB.PrefixCertificates.Cut1Depth1.Rows01
import P196.N228SpatialEightB.PrefixCertificates.Cut1Depth1.Rows02
import P196.N228SpatialEightB.PrefixCertificates.Cut1Depth1.Rows03
import P196.N228SpatialEightB.PrefixCertificates.Cut1Depth1.Rows04
import P196.N228SpatialEightB.PrefixCertificates.Cut1Depth1.Rows05
import P196.N228SpatialEightB.PrefixCertificates.Cut1Depth1.Rows06
import P196.N228SpatialEightB.PrefixCertificates.Cut1Depth1.Rows07
import P196.N228SpatialEightB.PrefixCertificates.Cut1Depth1.Rows08
import P196.N228SpatialEightB.PrefixCertificates.Cut1Depth1.Rows09
import P196.N228SpatialEightB.PrefixCertificates.Cut1Depth1.Rows10
import P196.N228SpatialEightB.PrefixCertificates.Cut1Depth1.Rows11
import P196.N228SpatialEightB.PrefixCertificates.Cut1Actual
namespace N228SpatialEightB.PrefixCertificates.Cut1Depth1
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
/-- Each original phase uses its own checked row, including the closing edge. -/
theorem rows_checked (t : Nat) (ht : t<228) :
    rowCheckB (Cut1Rows.rowAt t) 0 plateau
      (labelsAt t) (labelsAt ((t+1)%228))=true := by
  by_cases h114 : t<114
  · by_cases h57 : t<57
    · by_cases h28 : t<28
      · by_cases h14 : t<14
        · by_cases h7 : t<7
          · by_cases h3 : t<3
            · by_cases h1 : t<1
              · have he : t=0 := by omega
                subst t
                exact phase000_checked
              · by_cases h2 : t<2
                · have he : t=1 := by omega
                  subst t
                  exact phase001_checked
                · have he : t=2 := by omega
                  subst t
                  exact phase002_checked
            · by_cases h5 : t<5
              · by_cases h4 : t<4
                · have he : t=3 := by omega
                  subst t
                  exact phase003_checked
                · have he : t=4 := by omega
                  subst t
                  exact phase004_checked
              · by_cases h6 : t<6
                · have he : t=5 := by omega
                  subst t
                  exact phase005_checked
                · have he : t=6 := by omega
                  subst t
                  exact phase006_checked
          · by_cases h10 : t<10
            · by_cases h8 : t<8
              · have he : t=7 := by omega
                subst t
                exact phase007_checked
              · by_cases h9 : t<9
                · have he : t=8 := by omega
                  subst t
                  exact phase008_checked
                · have he : t=9 := by omega
                  subst t
                  exact phase009_checked
            · by_cases h12 : t<12
              · by_cases h11 : t<11
                · have he : t=10 := by omega
                  subst t
                  exact phase010_checked
                · have he : t=11 := by omega
                  subst t
                  exact phase011_checked
              · by_cases h13 : t<13
                · have he : t=12 := by omega
                  subst t
                  exact phase012_checked
                · have he : t=13 := by omega
                  subst t
                  exact phase013_checked
        · by_cases h21 : t<21
          · by_cases h17 : t<17
            · by_cases h15 : t<15
              · have he : t=14 := by omega
                subst t
                exact phase014_checked
              · by_cases h16 : t<16
                · have he : t=15 := by omega
                  subst t
                  exact phase015_checked
                · have he : t=16 := by omega
                  subst t
                  exact phase016_checked
            · by_cases h19 : t<19
              · by_cases h18 : t<18
                · have he : t=17 := by omega
                  subst t
                  exact phase017_checked
                · have he : t=18 := by omega
                  subst t
                  exact phase018_checked
              · by_cases h20 : t<20
                · have he : t=19 := by omega
                  subst t
                  exact phase019_checked
                · have he : t=20 := by omega
                  subst t
                  exact phase020_checked
          · by_cases h24 : t<24
            · by_cases h22 : t<22
              · have he : t=21 := by omega
                subst t
                exact phase021_checked
              · by_cases h23 : t<23
                · have he : t=22 := by omega
                  subst t
                  exact phase022_checked
                · have he : t=23 := by omega
                  subst t
                  exact phase023_checked
            · by_cases h26 : t<26
              · by_cases h25 : t<25
                · have he : t=24 := by omega
                  subst t
                  exact phase024_checked
                · have he : t=25 := by omega
                  subst t
                  exact phase025_checked
              · by_cases h27 : t<27
                · have he : t=26 := by omega
                  subst t
                  exact phase026_checked
                · have he : t=27 := by omega
                  subst t
                  exact phase027_checked
      · by_cases h42 : t<42
        · by_cases h35 : t<35
          · by_cases h31 : t<31
            · by_cases h29 : t<29
              · have he : t=28 := by omega
                subst t
                exact phase028_checked
              · by_cases h30 : t<30
                · have he : t=29 := by omega
                  subst t
                  exact phase029_checked
                · have he : t=30 := by omega
                  subst t
                  exact phase030_checked
            · by_cases h33 : t<33
              · by_cases h32 : t<32
                · have he : t=31 := by omega
                  subst t
                  exact phase031_checked
                · have he : t=32 := by omega
                  subst t
                  exact phase032_checked
              · by_cases h34 : t<34
                · have he : t=33 := by omega
                  subst t
                  exact phase033_checked
                · have he : t=34 := by omega
                  subst t
                  exact phase034_checked
          · by_cases h38 : t<38
            · by_cases h36 : t<36
              · have he : t=35 := by omega
                subst t
                exact phase035_checked
              · by_cases h37 : t<37
                · have he : t=36 := by omega
                  subst t
                  exact phase036_checked
                · have he : t=37 := by omega
                  subst t
                  exact phase037_checked
            · by_cases h40 : t<40
              · by_cases h39 : t<39
                · have he : t=38 := by omega
                  subst t
                  exact phase038_checked
                · have he : t=39 := by omega
                  subst t
                  exact phase039_checked
              · by_cases h41 : t<41
                · have he : t=40 := by omega
                  subst t
                  exact phase040_checked
                · have he : t=41 := by omega
                  subst t
                  exact phase041_checked
        · by_cases h49 : t<49
          · by_cases h45 : t<45
            · by_cases h43 : t<43
              · have he : t=42 := by omega
                subst t
                exact phase042_checked
              · by_cases h44 : t<44
                · have he : t=43 := by omega
                  subst t
                  exact phase043_checked
                · have he : t=44 := by omega
                  subst t
                  exact phase044_checked
            · by_cases h47 : t<47
              · by_cases h46 : t<46
                · have he : t=45 := by omega
                  subst t
                  exact phase045_checked
                · have he : t=46 := by omega
                  subst t
                  exact phase046_checked
              · by_cases h48 : t<48
                · have he : t=47 := by omega
                  subst t
                  exact phase047_checked
                · have he : t=48 := by omega
                  subst t
                  exact phase048_checked
          · by_cases h53 : t<53
            · by_cases h51 : t<51
              · by_cases h50 : t<50
                · have he : t=49 := by omega
                  subst t
                  exact phase049_checked
                · have he : t=50 := by omega
                  subst t
                  exact phase050_checked
              · by_cases h52 : t<52
                · have he : t=51 := by omega
                  subst t
                  exact phase051_checked
                · have he : t=52 := by omega
                  subst t
                  exact phase052_checked
            · by_cases h55 : t<55
              · by_cases h54 : t<54
                · have he : t=53 := by omega
                  subst t
                  exact phase053_checked
                · have he : t=54 := by omega
                  subst t
                  exact phase054_checked
              · by_cases h56 : t<56
                · have he : t=55 := by omega
                  subst t
                  exact phase055_checked
                · have he : t=56 := by omega
                  subst t
                  exact phase056_checked
    · by_cases h85 : t<85
      · by_cases h71 : t<71
        · by_cases h64 : t<64
          · by_cases h60 : t<60
            · by_cases h58 : t<58
              · have he : t=57 := by omega
                subst t
                exact phase057_checked
              · by_cases h59 : t<59
                · have he : t=58 := by omega
                  subst t
                  exact phase058_checked
                · have he : t=59 := by omega
                  subst t
                  exact phase059_checked
            · by_cases h62 : t<62
              · by_cases h61 : t<61
                · have he : t=60 := by omega
                  subst t
                  exact phase060_checked
                · have he : t=61 := by omega
                  subst t
                  exact phase061_checked
              · by_cases h63 : t<63
                · have he : t=62 := by omega
                  subst t
                  exact phase062_checked
                · have he : t=63 := by omega
                  subst t
                  exact phase063_checked
          · by_cases h67 : t<67
            · by_cases h65 : t<65
              · have he : t=64 := by omega
                subst t
                exact phase064_checked
              · by_cases h66 : t<66
                · have he : t=65 := by omega
                  subst t
                  exact phase065_checked
                · have he : t=66 := by omega
                  subst t
                  exact phase066_checked
            · by_cases h69 : t<69
              · by_cases h68 : t<68
                · have he : t=67 := by omega
                  subst t
                  exact phase067_checked
                · have he : t=68 := by omega
                  subst t
                  exact phase068_checked
              · by_cases h70 : t<70
                · have he : t=69 := by omega
                  subst t
                  exact phase069_checked
                · have he : t=70 := by omega
                  subst t
                  exact phase070_checked
        · by_cases h78 : t<78
          · by_cases h74 : t<74
            · by_cases h72 : t<72
              · have he : t=71 := by omega
                subst t
                exact phase071_checked
              · by_cases h73 : t<73
                · have he : t=72 := by omega
                  subst t
                  exact phase072_checked
                · have he : t=73 := by omega
                  subst t
                  exact phase073_checked
            · by_cases h76 : t<76
              · by_cases h75 : t<75
                · have he : t=74 := by omega
                  subst t
                  exact phase074_checked
                · have he : t=75 := by omega
                  subst t
                  exact phase075_checked
              · by_cases h77 : t<77
                · have he : t=76 := by omega
                  subst t
                  exact phase076_checked
                · have he : t=77 := by omega
                  subst t
                  exact phase077_checked
          · by_cases h81 : t<81
            · by_cases h79 : t<79
              · have he : t=78 := by omega
                subst t
                exact phase078_checked
              · by_cases h80 : t<80
                · have he : t=79 := by omega
                  subst t
                  exact phase079_checked
                · have he : t=80 := by omega
                  subst t
                  exact phase080_checked
            · by_cases h83 : t<83
              · by_cases h82 : t<82
                · have he : t=81 := by omega
                  subst t
                  exact phase081_checked
                · have he : t=82 := by omega
                  subst t
                  exact phase082_checked
              · by_cases h84 : t<84
                · have he : t=83 := by omega
                  subst t
                  exact phase083_checked
                · have he : t=84 := by omega
                  subst t
                  exact phase084_checked
      · by_cases h99 : t<99
        · by_cases h92 : t<92
          · by_cases h88 : t<88
            · by_cases h86 : t<86
              · have he : t=85 := by omega
                subst t
                exact phase085_checked
              · by_cases h87 : t<87
                · have he : t=86 := by omega
                  subst t
                  exact phase086_checked
                · have he : t=87 := by omega
                  subst t
                  exact phase087_checked
            · by_cases h90 : t<90
              · by_cases h89 : t<89
                · have he : t=88 := by omega
                  subst t
                  exact phase088_checked
                · have he : t=89 := by omega
                  subst t
                  exact phase089_checked
              · by_cases h91 : t<91
                · have he : t=90 := by omega
                  subst t
                  exact phase090_checked
                · have he : t=91 := by omega
                  subst t
                  exact phase091_checked
          · by_cases h95 : t<95
            · by_cases h93 : t<93
              · have he : t=92 := by omega
                subst t
                exact phase092_checked
              · by_cases h94 : t<94
                · have he : t=93 := by omega
                  subst t
                  exact phase093_checked
                · have he : t=94 := by omega
                  subst t
                  exact phase094_checked
            · by_cases h97 : t<97
              · by_cases h96 : t<96
                · have he : t=95 := by omega
                  subst t
                  exact phase095_checked
                · have he : t=96 := by omega
                  subst t
                  exact phase096_checked
              · by_cases h98 : t<98
                · have he : t=97 := by omega
                  subst t
                  exact phase097_checked
                · have he : t=98 := by omega
                  subst t
                  exact phase098_checked
        · by_cases h106 : t<106
          · by_cases h102 : t<102
            · by_cases h100 : t<100
              · have he : t=99 := by omega
                subst t
                exact phase099_checked
              · by_cases h101 : t<101
                · have he : t=100 := by omega
                  subst t
                  exact phase100_checked
                · have he : t=101 := by omega
                  subst t
                  exact phase101_checked
            · by_cases h104 : t<104
              · by_cases h103 : t<103
                · have he : t=102 := by omega
                  subst t
                  exact phase102_checked
                · have he : t=103 := by omega
                  subst t
                  exact phase103_checked
              · by_cases h105 : t<105
                · have he : t=104 := by omega
                  subst t
                  exact phase104_checked
                · have he : t=105 := by omega
                  subst t
                  exact phase105_checked
          · by_cases h110 : t<110
            · by_cases h108 : t<108
              · by_cases h107 : t<107
                · have he : t=106 := by omega
                  subst t
                  exact phase106_checked
                · have he : t=107 := by omega
                  subst t
                  exact phase107_checked
              · by_cases h109 : t<109
                · have he : t=108 := by omega
                  subst t
                  exact phase108_checked
                · have he : t=109 := by omega
                  subst t
                  exact phase109_checked
            · by_cases h112 : t<112
              · by_cases h111 : t<111
                · have he : t=110 := by omega
                  subst t
                  exact phase110_checked
                · have he : t=111 := by omega
                  subst t
                  exact phase111_checked
              · by_cases h113 : t<113
                · have he : t=112 := by omega
                  subst t
                  exact phase112_checked
                · have he : t=113 := by omega
                  subst t
                  exact phase113_checked
  · by_cases h171 : t<171
    · by_cases h142 : t<142
      · by_cases h128 : t<128
        · by_cases h121 : t<121
          · by_cases h117 : t<117
            · by_cases h115 : t<115
              · have he : t=114 := by omega
                subst t
                exact phase114_checked
              · by_cases h116 : t<116
                · have he : t=115 := by omega
                  subst t
                  exact phase115_checked
                · have he : t=116 := by omega
                  subst t
                  exact phase116_checked
            · by_cases h119 : t<119
              · by_cases h118 : t<118
                · have he : t=117 := by omega
                  subst t
                  exact phase117_checked
                · have he : t=118 := by omega
                  subst t
                  exact phase118_checked
              · by_cases h120 : t<120
                · have he : t=119 := by omega
                  subst t
                  exact phase119_checked
                · have he : t=120 := by omega
                  subst t
                  exact phase120_checked
          · by_cases h124 : t<124
            · by_cases h122 : t<122
              · have he : t=121 := by omega
                subst t
                exact phase121_checked
              · by_cases h123 : t<123
                · have he : t=122 := by omega
                  subst t
                  exact phase122_checked
                · have he : t=123 := by omega
                  subst t
                  exact phase123_checked
            · by_cases h126 : t<126
              · by_cases h125 : t<125
                · have he : t=124 := by omega
                  subst t
                  exact phase124_checked
                · have he : t=125 := by omega
                  subst t
                  exact phase125_checked
              · by_cases h127 : t<127
                · have he : t=126 := by omega
                  subst t
                  exact phase126_checked
                · have he : t=127 := by omega
                  subst t
                  exact phase127_checked
        · by_cases h135 : t<135
          · by_cases h131 : t<131
            · by_cases h129 : t<129
              · have he : t=128 := by omega
                subst t
                exact phase128_checked
              · by_cases h130 : t<130
                · have he : t=129 := by omega
                  subst t
                  exact phase129_checked
                · have he : t=130 := by omega
                  subst t
                  exact phase130_checked
            · by_cases h133 : t<133
              · by_cases h132 : t<132
                · have he : t=131 := by omega
                  subst t
                  exact phase131_checked
                · have he : t=132 := by omega
                  subst t
                  exact phase132_checked
              · by_cases h134 : t<134
                · have he : t=133 := by omega
                  subst t
                  exact phase133_checked
                · have he : t=134 := by omega
                  subst t
                  exact phase134_checked
          · by_cases h138 : t<138
            · by_cases h136 : t<136
              · have he : t=135 := by omega
                subst t
                exact phase135_checked
              · by_cases h137 : t<137
                · have he : t=136 := by omega
                  subst t
                  exact phase136_checked
                · have he : t=137 := by omega
                  subst t
                  exact phase137_checked
            · by_cases h140 : t<140
              · by_cases h139 : t<139
                · have he : t=138 := by omega
                  subst t
                  exact phase138_checked
                · have he : t=139 := by omega
                  subst t
                  exact phase139_checked
              · by_cases h141 : t<141
                · have he : t=140 := by omega
                  subst t
                  exact phase140_checked
                · have he : t=141 := by omega
                  subst t
                  exact phase141_checked
      · by_cases h156 : t<156
        · by_cases h149 : t<149
          · by_cases h145 : t<145
            · by_cases h143 : t<143
              · have he : t=142 := by omega
                subst t
                exact phase142_checked
              · by_cases h144 : t<144
                · have he : t=143 := by omega
                  subst t
                  exact phase143_checked
                · have he : t=144 := by omega
                  subst t
                  exact phase144_checked
            · by_cases h147 : t<147
              · by_cases h146 : t<146
                · have he : t=145 := by omega
                  subst t
                  exact phase145_checked
                · have he : t=146 := by omega
                  subst t
                  exact phase146_checked
              · by_cases h148 : t<148
                · have he : t=147 := by omega
                  subst t
                  exact phase147_checked
                · have he : t=148 := by omega
                  subst t
                  exact phase148_checked
          · by_cases h152 : t<152
            · by_cases h150 : t<150
              · have he : t=149 := by omega
                subst t
                exact phase149_checked
              · by_cases h151 : t<151
                · have he : t=150 := by omega
                  subst t
                  exact phase150_checked
                · have he : t=151 := by omega
                  subst t
                  exact phase151_checked
            · by_cases h154 : t<154
              · by_cases h153 : t<153
                · have he : t=152 := by omega
                  subst t
                  exact phase152_checked
                · have he : t=153 := by omega
                  subst t
                  exact phase153_checked
              · by_cases h155 : t<155
                · have he : t=154 := by omega
                  subst t
                  exact phase154_checked
                · have he : t=155 := by omega
                  subst t
                  exact phase155_checked
        · by_cases h163 : t<163
          · by_cases h159 : t<159
            · by_cases h157 : t<157
              · have he : t=156 := by omega
                subst t
                exact phase156_checked
              · by_cases h158 : t<158
                · have he : t=157 := by omega
                  subst t
                  exact phase157_checked
                · have he : t=158 := by omega
                  subst t
                  exact phase158_checked
            · by_cases h161 : t<161
              · by_cases h160 : t<160
                · have he : t=159 := by omega
                  subst t
                  exact phase159_checked
                · have he : t=160 := by omega
                  subst t
                  exact phase160_checked
              · by_cases h162 : t<162
                · have he : t=161 := by omega
                  subst t
                  exact phase161_checked
                · have he : t=162 := by omega
                  subst t
                  exact phase162_checked
          · by_cases h167 : t<167
            · by_cases h165 : t<165
              · by_cases h164 : t<164
                · have he : t=163 := by omega
                  subst t
                  exact phase163_checked
                · have he : t=164 := by omega
                  subst t
                  exact phase164_checked
              · by_cases h166 : t<166
                · have he : t=165 := by omega
                  subst t
                  exact phase165_checked
                · have he : t=166 := by omega
                  subst t
                  exact phase166_checked
            · by_cases h169 : t<169
              · by_cases h168 : t<168
                · have he : t=167 := by omega
                  subst t
                  exact phase167_checked
                · have he : t=168 := by omega
                  subst t
                  exact phase168_checked
              · by_cases h170 : t<170
                · have he : t=169 := by omega
                  subst t
                  exact phase169_checked
                · have he : t=170 := by omega
                  subst t
                  exact phase170_checked
    · by_cases h199 : t<199
      · by_cases h185 : t<185
        · by_cases h178 : t<178
          · by_cases h174 : t<174
            · by_cases h172 : t<172
              · have he : t=171 := by omega
                subst t
                exact phase171_checked
              · by_cases h173 : t<173
                · have he : t=172 := by omega
                  subst t
                  exact phase172_checked
                · have he : t=173 := by omega
                  subst t
                  exact phase173_checked
            · by_cases h176 : t<176
              · by_cases h175 : t<175
                · have he : t=174 := by omega
                  subst t
                  exact phase174_checked
                · have he : t=175 := by omega
                  subst t
                  exact phase175_checked
              · by_cases h177 : t<177
                · have he : t=176 := by omega
                  subst t
                  exact phase176_checked
                · have he : t=177 := by omega
                  subst t
                  exact phase177_checked
          · by_cases h181 : t<181
            · by_cases h179 : t<179
              · have he : t=178 := by omega
                subst t
                exact phase178_checked
              · by_cases h180 : t<180
                · have he : t=179 := by omega
                  subst t
                  exact phase179_checked
                · have he : t=180 := by omega
                  subst t
                  exact phase180_checked
            · by_cases h183 : t<183
              · by_cases h182 : t<182
                · have he : t=181 := by omega
                  subst t
                  exact phase181_checked
                · have he : t=182 := by omega
                  subst t
                  exact phase182_checked
              · by_cases h184 : t<184
                · have he : t=183 := by omega
                  subst t
                  exact phase183_checked
                · have he : t=184 := by omega
                  subst t
                  exact phase184_checked
        · by_cases h192 : t<192
          · by_cases h188 : t<188
            · by_cases h186 : t<186
              · have he : t=185 := by omega
                subst t
                exact phase185_checked
              · by_cases h187 : t<187
                · have he : t=186 := by omega
                  subst t
                  exact phase186_checked
                · have he : t=187 := by omega
                  subst t
                  exact phase187_checked
            · by_cases h190 : t<190
              · by_cases h189 : t<189
                · have he : t=188 := by omega
                  subst t
                  exact phase188_checked
                · have he : t=189 := by omega
                  subst t
                  exact phase189_checked
              · by_cases h191 : t<191
                · have he : t=190 := by omega
                  subst t
                  exact phase190_checked
                · have he : t=191 := by omega
                  subst t
                  exact phase191_checked
          · by_cases h195 : t<195
            · by_cases h193 : t<193
              · have he : t=192 := by omega
                subst t
                exact phase192_checked
              · by_cases h194 : t<194
                · have he : t=193 := by omega
                  subst t
                  exact phase193_checked
                · have he : t=194 := by omega
                  subst t
                  exact phase194_checked
            · by_cases h197 : t<197
              · by_cases h196 : t<196
                · have he : t=195 := by omega
                  subst t
                  exact phase195_checked
                · have he : t=196 := by omega
                  subst t
                  exact phase196_checked
              · by_cases h198 : t<198
                · have he : t=197 := by omega
                  subst t
                  exact phase197_checked
                · have he : t=198 := by omega
                  subst t
                  exact phase198_checked
      · by_cases h213 : t<213
        · by_cases h206 : t<206
          · by_cases h202 : t<202
            · by_cases h200 : t<200
              · have he : t=199 := by omega
                subst t
                exact phase199_checked
              · by_cases h201 : t<201
                · have he : t=200 := by omega
                  subst t
                  exact phase200_checked
                · have he : t=201 := by omega
                  subst t
                  exact phase201_checked
            · by_cases h204 : t<204
              · by_cases h203 : t<203
                · have he : t=202 := by omega
                  subst t
                  exact phase202_checked
                · have he : t=203 := by omega
                  subst t
                  exact phase203_checked
              · by_cases h205 : t<205
                · have he : t=204 := by omega
                  subst t
                  exact phase204_checked
                · have he : t=205 := by omega
                  subst t
                  exact phase205_checked
          · by_cases h209 : t<209
            · by_cases h207 : t<207
              · have he : t=206 := by omega
                subst t
                exact phase206_checked
              · by_cases h208 : t<208
                · have he : t=207 := by omega
                  subst t
                  exact phase207_checked
                · have he : t=208 := by omega
                  subst t
                  exact phase208_checked
            · by_cases h211 : t<211
              · by_cases h210 : t<210
                · have he : t=209 := by omega
                  subst t
                  exact phase209_checked
                · have he : t=210 := by omega
                  subst t
                  exact phase210_checked
              · by_cases h212 : t<212
                · have he : t=211 := by omega
                  subst t
                  exact phase211_checked
                · have he : t=212 := by omega
                  subst t
                  exact phase212_checked
        · by_cases h220 : t<220
          · by_cases h216 : t<216
            · by_cases h214 : t<214
              · have he : t=213 := by omega
                subst t
                exact phase213_checked
              · by_cases h215 : t<215
                · have he : t=214 := by omega
                  subst t
                  exact phase214_checked
                · have he : t=215 := by omega
                  subst t
                  exact phase215_checked
            · by_cases h218 : t<218
              · by_cases h217 : t<217
                · have he : t=216 := by omega
                  subst t
                  exact phase216_checked
                · have he : t=217 := by omega
                  subst t
                  exact phase217_checked
              · by_cases h219 : t<219
                · have he : t=218 := by omega
                  subst t
                  exact phase218_checked
                · have he : t=219 := by omega
                  subst t
                  exact phase219_checked
          · by_cases h224 : t<224
            · by_cases h222 : t<222
              · by_cases h221 : t<221
                · have he : t=220 := by omega
                  subst t
                  exact phase220_checked
                · have he : t=221 := by omega
                  subst t
                  exact phase221_checked
              · by_cases h223 : t<223
                · have he : t=222 := by omega
                  subst t
                  exact phase222_checked
                · have he : t=223 := by omega
                  subst t
                  exact phase223_checked
            · by_cases h226 : t<226
              · by_cases h225 : t<225
                · have he : t=224 := by omega
                  subst t
                  exact phase224_checked
                · have he : t=225 := by omega
                  subst t
                  exact phase225_checked
              · by_cases h227 : t<227
                · have he : t=226 := by omega
                  subst t
                  exact phase226_checked
                · have he : t=227 := by omega
                  subst t
                  exact phase227_checked

/-- The literal finite certificate applies to the actual physical row. -/
theorem rows_checked_actual (t : Nat) (ht : t<228) :
    rowCheckB (actualRow t 1) 0 plateau
      (labelsAt t) (labelsAt ((t+1)%228))=true :=
  cut1_rowCheckB_actual t 0 plateau
    (labelsAt t) (labelsAt ((t+1)%228)) ht (rows_checked t ht)
#print axioms rows_checked
#print axioms rows_checked_actual
end N228SpatialEightB.PrefixCertificates.Cut1Depth1
