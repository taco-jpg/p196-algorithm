import MWTraceValid00
import MWTraceValid01
import MWTraceValid02
import MWTraceValid03
import MWTraceValid04
import MWTraceValid05
import MWTraceValid06
import MWTraceValid07
import MWTraceValid08
import MWTraceValid09
import MWTraceValid10
import MWTraceValid11
import MWTraceValid12
import MWTraceValid13

namespace Fusion196.MultiwallRecharge
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem finite_valid : ∀t:Fin 139,Valid t.val := by
  intro t
  by_cases h0:t.val=0
  · rw [h0];exact valid_0
  by_cases h1:t.val=1
  · rw [h1];exact valid_1
  by_cases h2:t.val=2
  · rw [h2];exact valid_2
  by_cases h3:t.val=3
  · rw [h3];exact valid_3
  by_cases h4:t.val=4
  · rw [h4];exact valid_4
  by_cases h5:t.val=5
  · rw [h5];exact valid_5
  by_cases h6:t.val=6
  · rw [h6];exact valid_6
  by_cases h7:t.val=7
  · rw [h7];exact valid_7
  by_cases h8:t.val=8
  · rw [h8];exact valid_8
  by_cases h9:t.val=9
  · rw [h9];exact valid_9
  by_cases h10:t.val=10
  · rw [h10];exact valid_10
  by_cases h11:t.val=11
  · rw [h11];exact valid_11
  by_cases h12:t.val=12
  · rw [h12];exact valid_12
  by_cases h13:t.val=13
  · rw [h13];exact valid_13
  by_cases h14:t.val=14
  · rw [h14];exact valid_14
  by_cases h15:t.val=15
  · rw [h15];exact valid_15
  by_cases h16:t.val=16
  · rw [h16];exact valid_16
  by_cases h17:t.val=17
  · rw [h17];exact valid_17
  by_cases h18:t.val=18
  · rw [h18];exact valid_18
  by_cases h19:t.val=19
  · rw [h19];exact valid_19
  by_cases h20:t.val=20
  · rw [h20];exact valid_20
  by_cases h21:t.val=21
  · rw [h21];exact valid_21
  by_cases h22:t.val=22
  · rw [h22];exact valid_22
  by_cases h23:t.val=23
  · rw [h23];exact valid_23
  by_cases h24:t.val=24
  · rw [h24];exact valid_24
  by_cases h25:t.val=25
  · rw [h25];exact valid_25
  by_cases h26:t.val=26
  · rw [h26];exact valid_26
  by_cases h27:t.val=27
  · rw [h27];exact valid_27
  by_cases h28:t.val=28
  · rw [h28];exact valid_28
  by_cases h29:t.val=29
  · rw [h29];exact valid_29
  by_cases h30:t.val=30
  · rw [h30];exact valid_30
  by_cases h31:t.val=31
  · rw [h31];exact valid_31
  by_cases h32:t.val=32
  · rw [h32];exact valid_32
  by_cases h33:t.val=33
  · rw [h33];exact valid_33
  by_cases h34:t.val=34
  · rw [h34];exact valid_34
  by_cases h35:t.val=35
  · rw [h35];exact valid_35
  by_cases h36:t.val=36
  · rw [h36];exact valid_36
  by_cases h37:t.val=37
  · rw [h37];exact valid_37
  by_cases h38:t.val=38
  · rw [h38];exact valid_38
  by_cases h39:t.val=39
  · rw [h39];exact valid_39
  by_cases h40:t.val=40
  · rw [h40];exact valid_40
  by_cases h41:t.val=41
  · rw [h41];exact valid_41
  by_cases h42:t.val=42
  · rw [h42];exact valid_42
  by_cases h43:t.val=43
  · rw [h43];exact valid_43
  by_cases h44:t.val=44
  · rw [h44];exact valid_44
  by_cases h45:t.val=45
  · rw [h45];exact valid_45
  by_cases h46:t.val=46
  · rw [h46];exact valid_46
  by_cases h47:t.val=47
  · rw [h47];exact valid_47
  by_cases h48:t.val=48
  · rw [h48];exact valid_48
  by_cases h49:t.val=49
  · rw [h49];exact valid_49
  by_cases h50:t.val=50
  · rw [h50];exact valid_50
  by_cases h51:t.val=51
  · rw [h51];exact valid_51
  by_cases h52:t.val=52
  · rw [h52];exact valid_52
  by_cases h53:t.val=53
  · rw [h53];exact valid_53
  by_cases h54:t.val=54
  · rw [h54];exact valid_54
  by_cases h55:t.val=55
  · rw [h55];exact valid_55
  by_cases h56:t.val=56
  · rw [h56];exact valid_56
  by_cases h57:t.val=57
  · rw [h57];exact valid_57
  by_cases h58:t.val=58
  · rw [h58];exact valid_58
  by_cases h59:t.val=59
  · rw [h59];exact valid_59
  by_cases h60:t.val=60
  · rw [h60];exact valid_60
  by_cases h61:t.val=61
  · rw [h61];exact valid_61
  by_cases h62:t.val=62
  · rw [h62];exact valid_62
  by_cases h63:t.val=63
  · rw [h63];exact valid_63
  by_cases h64:t.val=64
  · rw [h64];exact valid_64
  by_cases h65:t.val=65
  · rw [h65];exact valid_65
  by_cases h66:t.val=66
  · rw [h66];exact valid_66
  by_cases h67:t.val=67
  · rw [h67];exact valid_67
  by_cases h68:t.val=68
  · rw [h68];exact valid_68
  by_cases h69:t.val=69
  · rw [h69];exact valid_69
  by_cases h70:t.val=70
  · rw [h70];exact valid_70
  by_cases h71:t.val=71
  · rw [h71];exact valid_71
  by_cases h72:t.val=72
  · rw [h72];exact valid_72
  by_cases h73:t.val=73
  · rw [h73];exact valid_73
  by_cases h74:t.val=74
  · rw [h74];exact valid_74
  by_cases h75:t.val=75
  · rw [h75];exact valid_75
  by_cases h76:t.val=76
  · rw [h76];exact valid_76
  by_cases h77:t.val=77
  · rw [h77];exact valid_77
  by_cases h78:t.val=78
  · rw [h78];exact valid_78
  by_cases h79:t.val=79
  · rw [h79];exact valid_79
  by_cases h80:t.val=80
  · rw [h80];exact valid_80
  by_cases h81:t.val=81
  · rw [h81];exact valid_81
  by_cases h82:t.val=82
  · rw [h82];exact valid_82
  by_cases h83:t.val=83
  · rw [h83];exact valid_83
  by_cases h84:t.val=84
  · rw [h84];exact valid_84
  by_cases h85:t.val=85
  · rw [h85];exact valid_85
  by_cases h86:t.val=86
  · rw [h86];exact valid_86
  by_cases h87:t.val=87
  · rw [h87];exact valid_87
  by_cases h88:t.val=88
  · rw [h88];exact valid_88
  by_cases h89:t.val=89
  · rw [h89];exact valid_89
  by_cases h90:t.val=90
  · rw [h90];exact valid_90
  by_cases h91:t.val=91
  · rw [h91];exact valid_91
  by_cases h92:t.val=92
  · rw [h92];exact valid_92
  by_cases h93:t.val=93
  · rw [h93];exact valid_93
  by_cases h94:t.val=94
  · rw [h94];exact valid_94
  by_cases h95:t.val=95
  · rw [h95];exact valid_95
  by_cases h96:t.val=96
  · rw [h96];exact valid_96
  by_cases h97:t.val=97
  · rw [h97];exact valid_97
  by_cases h98:t.val=98
  · rw [h98];exact valid_98
  by_cases h99:t.val=99
  · rw [h99];exact valid_99
  by_cases h100:t.val=100
  · rw [h100];exact valid_100
  by_cases h101:t.val=101
  · rw [h101];exact valid_101
  by_cases h102:t.val=102
  · rw [h102];exact valid_102
  by_cases h103:t.val=103
  · rw [h103];exact valid_103
  by_cases h104:t.val=104
  · rw [h104];exact valid_104
  by_cases h105:t.val=105
  · rw [h105];exact valid_105
  by_cases h106:t.val=106
  · rw [h106];exact valid_106
  by_cases h107:t.val=107
  · rw [h107];exact valid_107
  by_cases h108:t.val=108
  · rw [h108];exact valid_108
  by_cases h109:t.val=109
  · rw [h109];exact valid_109
  by_cases h110:t.val=110
  · rw [h110];exact valid_110
  by_cases h111:t.val=111
  · rw [h111];exact valid_111
  by_cases h112:t.val=112
  · rw [h112];exact valid_112
  by_cases h113:t.val=113
  · rw [h113];exact valid_113
  by_cases h114:t.val=114
  · rw [h114];exact valid_114
  by_cases h115:t.val=115
  · rw [h115];exact valid_115
  by_cases h116:t.val=116
  · rw [h116];exact valid_116
  by_cases h117:t.val=117
  · rw [h117];exact valid_117
  by_cases h118:t.val=118
  · rw [h118];exact valid_118
  by_cases h119:t.val=119
  · rw [h119];exact valid_119
  by_cases h120:t.val=120
  · rw [h120];exact valid_120
  by_cases h121:t.val=121
  · rw [h121];exact valid_121
  by_cases h122:t.val=122
  · rw [h122];exact valid_122
  by_cases h123:t.val=123
  · rw [h123];exact valid_123
  by_cases h124:t.val=124
  · rw [h124];exact valid_124
  by_cases h125:t.val=125
  · rw [h125];exact valid_125
  by_cases h126:t.val=126
  · rw [h126];exact valid_126
  by_cases h127:t.val=127
  · rw [h127];exact valid_127
  by_cases h128:t.val=128
  · rw [h128];exact valid_128
  by_cases h129:t.val=129
  · rw [h129];exact valid_129
  by_cases h130:t.val=130
  · rw [h130];exact valid_130
  by_cases h131:t.val=131
  · rw [h131];exact valid_131
  by_cases h132:t.val=132
  · rw [h132];exact valid_132
  by_cases h133:t.val=133
  · rw [h133];exact valid_133
  by_cases h134:t.val=134
  · rw [h134];exact valid_134
  by_cases h135:t.val=135
  · rw [h135];exact valid_135
  by_cases h136:t.val=136
  · rw [h136];exact valid_136
  by_cases h137:t.val=137
  · rw [h137];exact valid_137
  by_cases h138:t.val=138
  · rw [h138];exact valid_138
  have :=t.isLt
  omega

theorem repeat_column (s:State) (a b n:Nat) (ht:Transition s a s)
    (he:emit s a s.high=b):Walk s s (List.replicate n a) (List.replicate n b):=by
  subst b
  induction n with
  | zero=>exact Walk.nil s
  | succ n ih=>exact Walk.cons ht ih

theorem all_steps (t u v:Nat) (ht:t<139):CompleteStep (row t u v) (row (t+1) u v):=by
  obtain ⟨hg,hP,hX,hXe,hM,hY,hYe,hT,hEnd,hTail,hC⟩:=finite_valid ⟨t,ht⟩
  have P:=check_sound _ _ _ _ _ hP
  have M:=check_sound _ _ _ _ _ hM
  have T:=check_sound _ _ _ _ _ hT
  have X:=repeat_column _ _ _ u hX hXe
  have Y:=repeat_column _ _ _ v hY hYe
  refine ⟨(phase t).g,st t (raw t).length,
    pre (t+1)++List.replicate u (x (t+1))++mid (t+1)++List.replicate v (y (t+1))++ordTail t,
    hg,?_,hEnd,?_,hC⟩
  · exact appendWalk (appendWalk (appendWalk (appendWalk P X) M) Y) T
  · change (pre (t+1)++List.replicate u (x (t+1))++mid (t+1)++List.replicate v (y (t+1))++ordTail t)++
      (terminalExtra (st t (raw t).length) (phase t).center).toList=(row (t+1) u v).pairs
    simp only [List.append_assoc,hTail,row]

#print axioms finite_valid
#print axioms all_steps
end Fusion196.MultiwallRecharge
