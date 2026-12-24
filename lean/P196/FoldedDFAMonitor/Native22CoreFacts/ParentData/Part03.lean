import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

namespace Agent104.DFASafety.Native22CoreFacts.ParentData.Part03
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def parents : Array (Option Nat) := #[none, none, none, none, none, none, some 479, some 590, none, none, none, none, some 1269, none, none, none, none, none, none, some 831, none, none, none, none, some 97, some 1647, some 112, some 210, some 1319, none, none, none, none, some 935, some 936, some 938, some 939, some 940, some 941, some 942, some 943, some 944, some 946, some 947, some 948, some 949, some 950, some 951, some 952, some 953, some 954, some 955, some 956, some 957, some 958, some 959, some 960, some 961, some 962, some 963, some 964, some 965, some 966, some 967, some 968, some 969, some 970, some 972, some 973, some 974, some 975, some 976, some 977, some 978, some 979, some 980, some 981, some 982, some 983, some 984, some 985, some 987, some 988, some 989, some 990, some 992, some 993, some 994, some 995, some 996, some 998, some 999, some 1000, some 1001, some 1002, some 1003, some 1004, some 1005, some 1006, some 1007, some 1008, some 1009, some 1010, some 1011, some 1012, some 1013, some 1014, some 1015, some 1016, some 1017, some 1018, some 1019, some 1020, some 1021, some 1022, some 1023, some 1024, some 1025, some 1026, some 1027, some 1028, some 1029, some 1030, some 1031, some 1032, some 1033, some 1034, some 1035, some 1036, some 1037, some 1038, some 1039, some 1040, some 1041, some 1042, some 1043, some 1044, some 1045, some 1046, some 1047, some 1048, some 1049, some 1050, some 1051, some 1052, some 1054, some 1055, some 1056, some 1057, some 1058, some 1059, some 1060, some 1061, some 1062, some 1063, some 1064, some 1065, some 1066, some 1067, some 1068, some 1069, some 1070, some 1071, some 1072, some 1073, some 1074, some 1075, some 1076, some 1077, some 1078, some 1079, some 1080, some 1081, some 1082, some 1083, some 1084, some 1085, some 1086, some 1087, some 1088, some 1089, some 1090, some 1091, some 1092, some 1093, some 1094, some 1095, some 1096, some 1097, some 1098, some 1099, some 1100, some 1101, some 1102, some 1103, some 1104, some 1105, some 1106, some 1107, some 1108, some 1110, some 1111, some 1112, some 1113, some 1114, some 1115, some 1116, some 1117, some 1118, some 1119, some 1120, some 1121, some 1122, some 1123, some 1124, some 1125, some 1126, some 1127, some 1128, some 1129, some 1130, some 1131, some 1132, some 1133, some 1134, some 1135, some 1136, some 1137, some 1138, some 1139, some 1140, some 1141, some 1142, some 1143, some 1144, some 1145, some 1146, some 1147, some 1148, some 1149, some 1150, some 1151, some 1152, some 1153, some 1154, some 1155, some 1156, some 1157, some 1158, some 1159, some 1160, some 1161, some 1162, some 1163, some 1164, some 1165]

theorem parent_count : parents.size = 256 := by
  decide +kernel

#print axioms parent_count
end Agent104.DFASafety.Native22CoreFacts.ParentData.Part03
