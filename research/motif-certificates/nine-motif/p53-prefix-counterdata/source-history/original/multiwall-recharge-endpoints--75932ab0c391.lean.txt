import MultiwallRecharge
namespace Fusion196.MultiwallRecharge
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def P0 : List Nat := [10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12,9,9]
def W0 : List Nat := [6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8]
def Wr : List Nat := [8,14,12,12,11,6,9,2,2,5,18,16,8,1,11,18,0,12,13,0,14,0,4,9,4,2,9,13,8,12,13,11,17,6,8,1,10,18,16,10,2,12,12,3,13,11,9,4,18,5,6]
def Wc : List Nat := [12,13,0,14,9,7,5,15,6,6,16,8,2,0,8,17,10,12,1,7,5,6,10,5,9,16,14,9,14,18,4,18,5,6,18,0,7,17,10,2,0,13,16,16,9,12,7,6,6,4,10]
def A139 : List Nat := [5,2,7,12,0,3,14,15,5,9,0,9,3,4,18,11,9,15,9,10,14,10,5,12,0,13,9,9,17,4,0,3,9,17,13,1,13,1,3,4,11,5,11,9,1,9,3,18,18,1,10,18,12,18,11,10,6,4]
def M139 : List Nat := [14,10,6,12,18,8,1,5,13,13,16,4,5,14,9,1,10,1,0,0,16,1,4,14,17,16,12,14,2,8,8,11,9,8,3,8,0,7,3,7,11,16,8,8,16,11,7,3,7,0,8,3,8,9,11,8,8,2,14,12,16,17,14,4,1,16,0,0,1,10,1,9,14,5,5,5,4,0,0,8,9,5,4]
def S139 : List Nat := [2,4,7,15,13,2,9,1,9,15,17,13,16,17,2,13,18,16,3,4,8,12,9,9,8,16,6,9,11,3,3,2,16,3,8,1,0,3,3,11]

theorem repSum (a b x:Nat):
    List.replicate (a+b) x=List.replicate a x++List.replicate b x:=by
  induction a with
  |zero=>simp
  |succ a ih=>rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih];rfl

theorem entry_shape (u v:Nat):
    row 0 u v=
      ⟨P0++List.replicate (u+9) 9++W0++[18]++Wr++
        List.replicate (v+9) 9++Wc++[0],none⟩:=by
  change (⟨(P0++List.replicate 6 9)++List.replicate u 9++
      (List.replicate 3 9++W0++[18]++Wr++List.replicate 7 9)++
      List.replicate v 9++(List.replicate 2 9++Wc++[0]),none⟩:Word)=_
  have h1:List.replicate 6 9++List.replicate u 9++List.replicate 3 9=
      List.replicate (u+9) 9:=by
    rw [←repSum,←repSum]
    congr 1;omega
  have h2:List.replicate 7 9++List.replicate v 9++List.replicate 2 9=
      List.replicate (v+9) 9:=by
    rw [←repSum,←repSum]
    congr 1;omega
  congr 1
  calc
    _=P0++(List.replicate 6 9++List.replicate u 9++List.replicate 3 9)++
      W0++[18]++Wr++(List.replicate 7 9++List.replicate v 9++List.replicate 2 9)++Wc++[0]:=by
        simp only [List.append_assoc]
    _=_:=by rw [h1,h2]

theorem exit_shape (u v:Nat):
    row 139 u v=
      ⟨A139++List.replicate (u+30) 18++M139++List.replicate (v+32) 0++S139,some 2⟩:=by
  change (⟨(A139++List.replicate 1 18)++List.replicate u 18++
      (List.replicate 29 18++M139++List.replicate 1 0)++
      List.replicate v 0++(List.replicate 31 0++S139),some 2⟩:Word)=_
  have h1:List.replicate 1 18++List.replicate u 18++List.replicate 29 18=
      List.replicate (u+30) 18:=by
    rw [←repSum,←repSum]
    congr 1;omega
  have h2:List.replicate 1 0++List.replicate v 0++List.replicate 31 0=
      List.replicate (v+32) 0:=by
    rw [←repSum,←repSum]
    congr 1;omega
  congr 1
  calc
    _=A139++(List.replicate 1 18++List.replicate u 18++List.replicate 29 18)++
      M139++(List.replicate 1 0++List.replicate v 0++List.replicate 31 0)++S139:=by
        simp only [List.append_assoc]
    _=_:=by rw [h1,h2]

def SafePre (t:Nat):Prop :=
  (pre t).any (fun q=>decide (9<q ∧ q≠11))=true
instance (t:Nat):Decidable (SafePre t):=by unfold SafePre;infer_instance

theorem safe_0:SafePre 0:=by decide +kernel
theorem safe_1:SafePre 1:=by decide +kernel
theorem safe_2:SafePre 2:=by decide +kernel
theorem safe_3:SafePre 3:=by decide +kernel
theorem safe_4:SafePre 4:=by decide +kernel
theorem safe_5:SafePre 5:=by decide +kernel
theorem safe_6:SafePre 6:=by decide +kernel
theorem safe_7:SafePre 7:=by decide +kernel
theorem safe_8:SafePre 8:=by decide +kernel
theorem safe_9:SafePre 9:=by decide +kernel
theorem safe_10:SafePre 10:=by decide +kernel
theorem safe_11:SafePre 11:=by decide +kernel
theorem safe_12:SafePre 12:=by decide +kernel
theorem safe_13:SafePre 13:=by decide +kernel
theorem safe_14:SafePre 14:=by decide +kernel
theorem safe_15:SafePre 15:=by decide +kernel
theorem safe_16:SafePre 16:=by decide +kernel
theorem safe_17:SafePre 17:=by decide +kernel
theorem safe_18:SafePre 18:=by decide +kernel
theorem safe_19:SafePre 19:=by decide +kernel
theorem safe_20:SafePre 20:=by decide +kernel
theorem safe_21:SafePre 21:=by decide +kernel
theorem safe_22:SafePre 22:=by decide +kernel
theorem safe_23:SafePre 23:=by decide +kernel
theorem safe_24:SafePre 24:=by decide +kernel
theorem safe_25:SafePre 25:=by decide +kernel
theorem safe_26:SafePre 26:=by decide +kernel
theorem safe_27:SafePre 27:=by decide +kernel
theorem safe_28:SafePre 28:=by decide +kernel
theorem safe_29:SafePre 29:=by decide +kernel
theorem safe_30:SafePre 30:=by decide +kernel
theorem safe_31:SafePre 31:=by decide +kernel
theorem safe_32:SafePre 32:=by decide +kernel
theorem safe_33:SafePre 33:=by decide +kernel
theorem safe_34:SafePre 34:=by decide +kernel
theorem safe_35:SafePre 35:=by decide +kernel
theorem safe_36:SafePre 36:=by decide +kernel
theorem safe_37:SafePre 37:=by decide +kernel
theorem safe_38:SafePre 38:=by decide +kernel
theorem safe_39:SafePre 39:=by decide +kernel
theorem safe_40:SafePre 40:=by decide +kernel
theorem safe_41:SafePre 41:=by decide +kernel
theorem safe_42:SafePre 42:=by decide +kernel
theorem safe_43:SafePre 43:=by decide +kernel
theorem safe_44:SafePre 44:=by decide +kernel
theorem safe_45:SafePre 45:=by decide +kernel
theorem safe_46:SafePre 46:=by decide +kernel
theorem safe_47:SafePre 47:=by decide +kernel
theorem safe_48:SafePre 48:=by decide +kernel
theorem safe_49:SafePre 49:=by decide +kernel
theorem safe_50:SafePre 50:=by decide +kernel
theorem safe_51:SafePre 51:=by decide +kernel
theorem safe_52:SafePre 52:=by decide +kernel
theorem safe_53:SafePre 53:=by decide +kernel
theorem safe_54:SafePre 54:=by decide +kernel
theorem safe_55:SafePre 55:=by decide +kernel
theorem safe_56:SafePre 56:=by decide +kernel
theorem safe_57:SafePre 57:=by decide +kernel
theorem safe_58:SafePre 58:=by decide +kernel
theorem safe_59:SafePre 59:=by decide +kernel
theorem safe_60:SafePre 60:=by decide +kernel
theorem safe_61:SafePre 61:=by decide +kernel
theorem safe_62:SafePre 62:=by decide +kernel
theorem safe_63:SafePre 63:=by decide +kernel
theorem safe_64:SafePre 64:=by decide +kernel
theorem safe_65:SafePre 65:=by decide +kernel
theorem safe_66:SafePre 66:=by decide +kernel
theorem safe_67:SafePre 67:=by decide +kernel
theorem safe_68:SafePre 68:=by decide +kernel
theorem safe_69:SafePre 69:=by decide +kernel
theorem safe_70:SafePre 70:=by decide +kernel
theorem safe_71:SafePre 71:=by decide +kernel
theorem safe_72:SafePre 72:=by decide +kernel
theorem safe_73:SafePre 73:=by decide +kernel
theorem safe_74:SafePre 74:=by decide +kernel
theorem safe_75:SafePre 75:=by decide +kernel
theorem safe_76:SafePre 76:=by decide +kernel
theorem safe_77:SafePre 77:=by decide +kernel
theorem safe_78:SafePre 78:=by decide +kernel
theorem safe_79:SafePre 79:=by decide +kernel
theorem safe_80:SafePre 80:=by decide +kernel
theorem safe_81:SafePre 81:=by decide +kernel
theorem safe_82:SafePre 82:=by decide +kernel
theorem safe_83:SafePre 83:=by decide +kernel
theorem safe_84:SafePre 84:=by decide +kernel
theorem safe_85:SafePre 85:=by decide +kernel
theorem safe_86:SafePre 86:=by decide +kernel
theorem safe_87:SafePre 87:=by decide +kernel
theorem safe_88:SafePre 88:=by decide +kernel
theorem safe_89:SafePre 89:=by decide +kernel
theorem safe_90:SafePre 90:=by decide +kernel
theorem safe_91:SafePre 91:=by decide +kernel
theorem safe_92:SafePre 92:=by decide +kernel
theorem safe_93:SafePre 93:=by decide +kernel
theorem safe_94:SafePre 94:=by decide +kernel
theorem safe_95:SafePre 95:=by decide +kernel
theorem safe_96:SafePre 96:=by decide +kernel
theorem safe_97:SafePre 97:=by decide +kernel
theorem safe_98:SafePre 98:=by decide +kernel
theorem safe_99:SafePre 99:=by decide +kernel
theorem safe_100:SafePre 100:=by decide +kernel
theorem safe_101:SafePre 101:=by decide +kernel
theorem safe_102:SafePre 102:=by decide +kernel
theorem safe_103:SafePre 103:=by decide +kernel
theorem safe_104:SafePre 104:=by decide +kernel
theorem safe_105:SafePre 105:=by decide +kernel
theorem safe_106:SafePre 106:=by decide +kernel
theorem safe_107:SafePre 107:=by decide +kernel
theorem safe_108:SafePre 108:=by decide +kernel
theorem safe_109:SafePre 109:=by decide +kernel
theorem safe_110:SafePre 110:=by decide +kernel
theorem safe_111:SafePre 111:=by decide +kernel
theorem safe_112:SafePre 112:=by decide +kernel
theorem safe_113:SafePre 113:=by decide +kernel
theorem safe_114:SafePre 114:=by decide +kernel
theorem safe_115:SafePre 115:=by decide +kernel
theorem safe_116:SafePre 116:=by decide +kernel
theorem safe_117:SafePre 117:=by decide +kernel
theorem safe_118:SafePre 118:=by decide +kernel
theorem safe_119:SafePre 119:=by decide +kernel
theorem safe_120:SafePre 120:=by decide +kernel
theorem safe_121:SafePre 121:=by decide +kernel
theorem safe_122:SafePre 122:=by decide +kernel
theorem safe_123:SafePre 123:=by decide +kernel
theorem safe_124:SafePre 124:=by decide +kernel
theorem safe_125:SafePre 125:=by decide +kernel
theorem safe_126:SafePre 126:=by decide +kernel
theorem safe_127:SafePre 127:=by decide +kernel
theorem safe_128:SafePre 128:=by decide +kernel
theorem safe_129:SafePre 129:=by decide +kernel
theorem safe_130:SafePre 130:=by decide +kernel
theorem safe_131:SafePre 131:=by decide +kernel
theorem safe_132:SafePre 132:=by decide +kernel
theorem safe_133:SafePre 133:=by decide +kernel
theorem safe_134:SafePre 134:=by decide +kernel
theorem safe_135:SafePre 135:=by decide +kernel
theorem safe_136:SafePre 136:=by decide +kernel
theorem safe_137:SafePre 137:=by decide +kernel
theorem safe_138:SafePre 138:=by decide +kernel
theorem safe_139:SafePre 139:=by decide +kernel

theorem safe_pre (t:Nat) (ht:t<140):SafePre t:=by
  by_cases h0:t=0
  · rw [h0];exact safe_0
  by_cases h1:t=1
  · rw [h1];exact safe_1
  by_cases h2:t=2
  · rw [h2];exact safe_2
  by_cases h3:t=3
  · rw [h3];exact safe_3
  by_cases h4:t=4
  · rw [h4];exact safe_4
  by_cases h5:t=5
  · rw [h5];exact safe_5
  by_cases h6:t=6
  · rw [h6];exact safe_6
  by_cases h7:t=7
  · rw [h7];exact safe_7
  by_cases h8:t=8
  · rw [h8];exact safe_8
  by_cases h9:t=9
  · rw [h9];exact safe_9
  by_cases h10:t=10
  · rw [h10];exact safe_10
  by_cases h11:t=11
  · rw [h11];exact safe_11
  by_cases h12:t=12
  · rw [h12];exact safe_12
  by_cases h13:t=13
  · rw [h13];exact safe_13
  by_cases h14:t=14
  · rw [h14];exact safe_14
  by_cases h15:t=15
  · rw [h15];exact safe_15
  by_cases h16:t=16
  · rw [h16];exact safe_16
  by_cases h17:t=17
  · rw [h17];exact safe_17
  by_cases h18:t=18
  · rw [h18];exact safe_18
  by_cases h19:t=19
  · rw [h19];exact safe_19
  by_cases h20:t=20
  · rw [h20];exact safe_20
  by_cases h21:t=21
  · rw [h21];exact safe_21
  by_cases h22:t=22
  · rw [h22];exact safe_22
  by_cases h23:t=23
  · rw [h23];exact safe_23
  by_cases h24:t=24
  · rw [h24];exact safe_24
  by_cases h25:t=25
  · rw [h25];exact safe_25
  by_cases h26:t=26
  · rw [h26];exact safe_26
  by_cases h27:t=27
  · rw [h27];exact safe_27
  by_cases h28:t=28
  · rw [h28];exact safe_28
  by_cases h29:t=29
  · rw [h29];exact safe_29
  by_cases h30:t=30
  · rw [h30];exact safe_30
  by_cases h31:t=31
  · rw [h31];exact safe_31
  by_cases h32:t=32
  · rw [h32];exact safe_32
  by_cases h33:t=33
  · rw [h33];exact safe_33
  by_cases h34:t=34
  · rw [h34];exact safe_34
  by_cases h35:t=35
  · rw [h35];exact safe_35
  by_cases h36:t=36
  · rw [h36];exact safe_36
  by_cases h37:t=37
  · rw [h37];exact safe_37
  by_cases h38:t=38
  · rw [h38];exact safe_38
  by_cases h39:t=39
  · rw [h39];exact safe_39
  by_cases h40:t=40
  · rw [h40];exact safe_40
  by_cases h41:t=41
  · rw [h41];exact safe_41
  by_cases h42:t=42
  · rw [h42];exact safe_42
  by_cases h43:t=43
  · rw [h43];exact safe_43
  by_cases h44:t=44
  · rw [h44];exact safe_44
  by_cases h45:t=45
  · rw [h45];exact safe_45
  by_cases h46:t=46
  · rw [h46];exact safe_46
  by_cases h47:t=47
  · rw [h47];exact safe_47
  by_cases h48:t=48
  · rw [h48];exact safe_48
  by_cases h49:t=49
  · rw [h49];exact safe_49
  by_cases h50:t=50
  · rw [h50];exact safe_50
  by_cases h51:t=51
  · rw [h51];exact safe_51
  by_cases h52:t=52
  · rw [h52];exact safe_52
  by_cases h53:t=53
  · rw [h53];exact safe_53
  by_cases h54:t=54
  · rw [h54];exact safe_54
  by_cases h55:t=55
  · rw [h55];exact safe_55
  by_cases h56:t=56
  · rw [h56];exact safe_56
  by_cases h57:t=57
  · rw [h57];exact safe_57
  by_cases h58:t=58
  · rw [h58];exact safe_58
  by_cases h59:t=59
  · rw [h59];exact safe_59
  by_cases h60:t=60
  · rw [h60];exact safe_60
  by_cases h61:t=61
  · rw [h61];exact safe_61
  by_cases h62:t=62
  · rw [h62];exact safe_62
  by_cases h63:t=63
  · rw [h63];exact safe_63
  by_cases h64:t=64
  · rw [h64];exact safe_64
  by_cases h65:t=65
  · rw [h65];exact safe_65
  by_cases h66:t=66
  · rw [h66];exact safe_66
  by_cases h67:t=67
  · rw [h67];exact safe_67
  by_cases h68:t=68
  · rw [h68];exact safe_68
  by_cases h69:t=69
  · rw [h69];exact safe_69
  by_cases h70:t=70
  · rw [h70];exact safe_70
  by_cases h71:t=71
  · rw [h71];exact safe_71
  by_cases h72:t=72
  · rw [h72];exact safe_72
  by_cases h73:t=73
  · rw [h73];exact safe_73
  by_cases h74:t=74
  · rw [h74];exact safe_74
  by_cases h75:t=75
  · rw [h75];exact safe_75
  by_cases h76:t=76
  · rw [h76];exact safe_76
  by_cases h77:t=77
  · rw [h77];exact safe_77
  by_cases h78:t=78
  · rw [h78];exact safe_78
  by_cases h79:t=79
  · rw [h79];exact safe_79
  by_cases h80:t=80
  · rw [h80];exact safe_80
  by_cases h81:t=81
  · rw [h81];exact safe_81
  by_cases h82:t=82
  · rw [h82];exact safe_82
  by_cases h83:t=83
  · rw [h83];exact safe_83
  by_cases h84:t=84
  · rw [h84];exact safe_84
  by_cases h85:t=85
  · rw [h85];exact safe_85
  by_cases h86:t=86
  · rw [h86];exact safe_86
  by_cases h87:t=87
  · rw [h87];exact safe_87
  by_cases h88:t=88
  · rw [h88];exact safe_88
  by_cases h89:t=89
  · rw [h89];exact safe_89
  by_cases h90:t=90
  · rw [h90];exact safe_90
  by_cases h91:t=91
  · rw [h91];exact safe_91
  by_cases h92:t=92
  · rw [h92];exact safe_92
  by_cases h93:t=93
  · rw [h93];exact safe_93
  by_cases h94:t=94
  · rw [h94];exact safe_94
  by_cases h95:t=95
  · rw [h95];exact safe_95
  by_cases h96:t=96
  · rw [h96];exact safe_96
  by_cases h97:t=97
  · rw [h97];exact safe_97
  by_cases h98:t=98
  · rw [h98];exact safe_98
  by_cases h99:t=99
  · rw [h99];exact safe_99
  by_cases h100:t=100
  · rw [h100];exact safe_100
  by_cases h101:t=101
  · rw [h101];exact safe_101
  by_cases h102:t=102
  · rw [h102];exact safe_102
  by_cases h103:t=103
  · rw [h103];exact safe_103
  by_cases h104:t=104
  · rw [h104];exact safe_104
  by_cases h105:t=105
  · rw [h105];exact safe_105
  by_cases h106:t=106
  · rw [h106];exact safe_106
  by_cases h107:t=107
  · rw [h107];exact safe_107
  by_cases h108:t=108
  · rw [h108];exact safe_108
  by_cases h109:t=109
  · rw [h109];exact safe_109
  by_cases h110:t=110
  · rw [h110];exact safe_110
  by_cases h111:t=111
  · rw [h111];exact safe_111
  by_cases h112:t=112
  · rw [h112];exact safe_112
  by_cases h113:t=113
  · rw [h113];exact safe_113
  by_cases h114:t=114
  · rw [h114];exact safe_114
  by_cases h115:t=115
  · rw [h115];exact safe_115
  by_cases h116:t=116
  · rw [h116];exact safe_116
  by_cases h117:t=117
  · rw [h117];exact safe_117
  by_cases h118:t=118
  · rw [h118];exact safe_118
  by_cases h119:t=119
  · rw [h119];exact safe_119
  by_cases h120:t=120
  · rw [h120];exact safe_120
  by_cases h121:t=121
  · rw [h121];exact safe_121
  by_cases h122:t=122
  · rw [h122];exact safe_122
  by_cases h123:t=123
  · rw [h123];exact safe_123
  by_cases h124:t=124
  · rw [h124];exact safe_124
  by_cases h125:t=125
  · rw [h125];exact safe_125
  by_cases h126:t=126
  · rw [h126];exact safe_126
  by_cases h127:t=127
  · rw [h127];exact safe_127
  by_cases h128:t=128
  · rw [h128];exact safe_128
  by_cases h129:t=129
  · rw [h129];exact safe_129
  by_cases h130:t=130
  · rw [h130];exact safe_130
  by_cases h131:t=131
  · rw [h131];exact safe_131
  by_cases h132:t=132
  · rw [h132];exact safe_132
  by_cases h133:t=133
  · rw [h133];exact safe_133
  by_cases h134:t=134
  · rw [h134];exact safe_134
  by_cases h135:t=135
  · rw [h135];exact safe_135
  by_cases h136:t=136
  · rw [h136];exact safe_136
  by_cases h137:t=137
  · rw [h137];exact safe_137
  by_cases h138:t=138
  · rw [h138];exact safe_138
  by_cases h139:t=139
  · rw [h139];exact safe_139
  omega

theorem safe_row (t u v:Nat) (ht:t<140):
    ∃q,q∈(row t u v).pairs∧9<q∧q≠11:=by
  have h:=safe_pre t ht
  obtain ⟨q,hq,hv⟩:=List.any_eq_true.mp h
  have he:9<q∧q≠11:=of_decide_eq_true hv
  refine ⟨q,?_,he⟩
  unfold row
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl hq)))

#print axioms entry_shape
#print axioms exit_shape
#print axioms safe_row
end Fusion196.MultiwallRecharge
