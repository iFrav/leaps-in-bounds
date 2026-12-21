module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB0
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB1
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB2
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB3
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB4
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB5
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB6
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB7
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB8
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB9
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB10
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB11
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB12
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB13
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB14
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB15
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB16
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB17
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB18
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB19
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB20
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB21
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB22
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB23
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB24
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB25
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB26
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB27
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB28
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB29
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB30
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB31
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB32
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB33
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB34
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB35
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB36
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB37
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB38
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB39
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB40
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB41
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB42
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB43
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelB44

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs

theorem rall_161 : (List.range' 1430 0).all (fun k => Qc k && Qs k) = true := rfl

theorem rall_160 : (List.range' 1422 8).all (fun k => Qc k && Qs k) = true :=
  all_split 1422 8 0 1430 8 rfl rfl blk1422 rall_161

theorem rall_159 : (List.range' 1408 22).all (fun k => Qc k && Qs k) = true :=
  all_split 1408 14 8 1422 22 rfl rfl blk1408 rall_160

theorem rall_158 : (List.range' 1397 33).all (fun k => Qc k && Qs k) = true :=
  all_split 1397 11 22 1408 33 rfl rfl blk1397 rall_159

theorem rall_157 : (List.range' 1386 44).all (fun k => Qc k && Qs k) = true :=
  all_split 1386 11 33 1397 44 rfl rfl blk1386 rall_158

theorem rall_156 : (List.range' 1379 51).all (fun k => Qc k && Qs k) = true :=
  all_split 1379 7 44 1386 51 rfl rfl blk1379 rall_157

theorem rall_155 : (List.range' 1370 60).all (fun k => Qc k && Qs k) = true :=
  all_split 1370 9 51 1379 60 rfl rfl blk1370 rall_156

theorem rall_154 : (List.range' 1356 74).all (fun k => Qc k && Qs k) = true :=
  all_split 1356 14 60 1370 74 rfl rfl blk1356 rall_155

theorem rall_153 : (List.range' 1346 84).all (fun k => Qc k && Qs k) = true :=
  all_split 1346 10 74 1356 84 rfl rfl blk1346 rall_154

theorem rall_152 : (List.range' 1336 94).all (fun k => Qc k && Qs k) = true :=
  all_split 1336 10 84 1346 94 rfl rfl blk1336 rall_153

theorem rall_151 : (List.range' 1320 110).all (fun k => Qc k && Qs k) = true :=
  all_split 1320 16 94 1336 110 rfl rfl blk1320 rall_152

theorem rall_150 : (List.range' 1312 118).all (fun k => Qc k && Qs k) = true :=
  all_split 1312 8 110 1320 118 rfl rfl blk1312 rall_151

theorem rall_149 : (List.range' 1296 134).all (fun k => Qc k && Qs k) = true :=
  all_split 1296 16 118 1312 134 rfl rfl blk1296 rall_150

theorem rall_148 : (List.range' 1288 142).all (fun k => Qc k && Qs k) = true :=
  all_split 1288 8 134 1296 142 rfl rfl blk1288 rall_149

theorem rall_147 : (List.range' 1276 154).all (fun k => Qc k && Qs k) = true :=
  all_split 1276 12 142 1288 154 rfl rfl blk1276 rall_148

theorem rall_146 : (List.range' 1265 165).all (fun k => Qc k && Qs k) = true :=
  all_split 1265 11 154 1276 165 rfl rfl blk1265 rall_147

theorem rall_145 : (List.range' 1256 174).all (fun k => Qc k && Qs k) = true :=
  all_split 1256 9 165 1265 174 rfl rfl blk1256 rall_146

theorem rall_144 : (List.range' 1246 184).all (fun k => Qc k && Qs k) = true :=
  all_split 1246 10 174 1256 184 rfl rfl blk1246 rall_145

theorem rall_143 : (List.range' 1240 190).all (fun k => Qc k && Qs k) = true :=
  all_split 1240 6 184 1246 190 rfl rfl blk1240 rall_144

theorem rall_142 : (List.range' 1231 199).all (fun k => Qc k && Qs k) = true :=
  all_split 1231 9 190 1240 199 rfl rfl blk1231 rall_143

theorem rall_141 : (List.range' 1221 209).all (fun k => Qc k && Qs k) = true :=
  all_split 1221 10 199 1231 209 rfl rfl blk1221 rall_142

theorem rall_140 : (List.range' 1213 217).all (fun k => Qc k && Qs k) = true :=
  all_split 1213 8 209 1221 217 rfl rfl blk1213 rall_141

theorem rall_139 : (List.range' 1201 229).all (fun k => Qc k && Qs k) = true :=
  all_split 1201 12 217 1213 229 rfl rfl blk1201 rall_140

theorem rall_138 : (List.range' 1193 237).all (fun k => Qc k && Qs k) = true :=
  all_split 1193 8 229 1201 237 rfl rfl blk1193 rall_139

theorem rall_137 : (List.range' 1185 245).all (fun k => Qc k && Qs k) = true :=
  all_split 1185 8 237 1193 245 rfl rfl blk1185 rall_138

theorem rall_136 : (List.range' 1178 252).all (fun k => Qc k && Qs k) = true :=
  all_split 1178 7 245 1185 252 rfl rfl blk1178 rall_137

theorem rall_135 : (List.range' 1168 262).all (fun k => Qc k && Qs k) = true :=
  all_split 1168 10 252 1178 262 rfl rfl blk1168 rall_136

theorem rall_134 : (List.range' 1160 270).all (fun k => Qc k && Qs k) = true :=
  all_split 1160 8 262 1168 270 rfl rfl blk1160 rall_135

theorem rall_133 : (List.range' 1148 282).all (fun k => Qc k && Qs k) = true :=
  all_split 1148 12 270 1160 282 rfl rfl blk1148 rall_134

theorem rall_132 : (List.range' 1122 308).all (fun k => Qc k && Qs k) = true :=
  all_split 1122 26 282 1148 308 rfl rfl blk1122 rall_133

theorem rall_131 : (List.range' 1107 323).all (fun k => Qc k && Qs k) = true :=
  all_split 1107 15 308 1122 323 rfl rfl blk1107 rall_132

theorem rall_130 : (List.range' 1094 336).all (fun k => Qc k && Qs k) = true :=
  all_split 1094 13 323 1107 336 rfl rfl blk1094 rall_131

theorem rall_129 : (List.range' 1081 349).all (fun k => Qc k && Qs k) = true :=
  all_split 1081 13 336 1094 349 rfl rfl blk1081 rall_130

theorem rall_128 : (List.range' 1069 361).all (fun k => Qc k && Qs k) = true :=
  all_split 1069 12 349 1081 361 rfl rfl blk1069 rall_129

theorem rall_127 : (List.range' 1058 372).all (fun k => Qc k && Qs k) = true :=
  all_split 1058 11 361 1069 372 rfl rfl blk1058 rall_128

theorem rall_126 : (List.range' 1045 385).all (fun k => Qc k && Qs k) = true :=
  all_split 1045 13 372 1058 385 rfl rfl blk1045 rall_127

theorem rall_125 : (List.range' 1035 395).all (fun k => Qc k && Qs k) = true :=
  all_split 1035 10 385 1045 395 rfl rfl blk1035 rall_126

theorem rall_124 : (List.range' 1026 404).all (fun k => Qc k && Qs k) = true :=
  all_split 1026 9 395 1035 404 rfl rfl blk1026 rall_125

theorem rall_123 : (List.range' 1012 418).all (fun k => Qc k && Qs k) = true :=
  all_split 1012 14 404 1026 418 rfl rfl blk1012 rall_124

theorem rall_122 : (List.range' 988 442).all (fun k => Qc k && Qs k) = true :=
  all_split 988 24 418 1012 442 rfl rfl blk988 rall_123

theorem rall_121 : (List.range' 973 457).all (fun k => Qc k && Qs k) = true :=
  all_split 973 15 442 988 457 rfl rfl blk973 rall_122

theorem rall_120 : (List.range' 957 473).all (fun k => Qc k && Qs k) = true :=
  all_split 957 16 457 973 473 rfl rfl blk957 rall_121

theorem rall_119 : (List.range' 949 481).all (fun k => Qc k && Qs k) = true :=
  all_split 949 8 473 957 481 rfl rfl blk949 rall_120

theorem rall_118 : (List.range' 934 496).all (fun k => Qc k && Qs k) = true :=
  all_split 934 15 481 949 496 rfl rfl blk934 rall_119

theorem rall_117 : (List.range' 928 502).all (fun k => Qc k && Qs k) = true :=
  all_split 928 6 496 934 502 rfl rfl blk928 rall_118

theorem rall_116 : (List.range' 921 509).all (fun k => Qc k && Qs k) = true :=
  all_split 921 7 502 928 509 rfl rfl blk921 rall_117

theorem rall_115 : (List.range' 909 521).all (fun k => Qc k && Qs k) = true :=
  all_split 909 12 509 921 521 rfl rfl blk909 rall_116

theorem rall_114 : (List.range' 901 529).all (fun k => Qc k && Qs k) = true :=
  all_split 901 8 521 909 529 rfl rfl blk901 rall_115

theorem rall_113 : (List.range' 895 535).all (fun k => Qc k && Qs k) = true :=
  all_split 895 6 529 901 535 rfl rfl blk895 rall_114

theorem rall_112 : (List.range' 882 548).all (fun k => Qc k && Qs k) = true :=
  all_split 882 13 535 895 548 rfl rfl blk882 rall_113

theorem rall_111 : (List.range' 873 557).all (fun k => Qc k && Qs k) = true :=
  all_split 873 9 548 882 557 rfl rfl blk873 rall_112

theorem rall_110 : (List.range' 867 563).all (fun k => Qc k && Qs k) = true :=
  all_split 867 6 557 873 563 rfl rfl blk867 rall_111

theorem rall_109 : (List.range' 858 572).all (fun k => Qc k && Qs k) = true :=
  all_split 858 9 563 867 572 rfl rfl blk858 rall_110

theorem rall_108 : (List.range' 851 579).all (fun k => Qc k && Qs k) = true :=
  all_split 851 7 572 858 579 rfl rfl blk851 rall_109

theorem rall_107 : (List.range' 843 587).all (fun k => Qc k && Qs k) = true :=
  all_split 843 8 579 851 587 rfl rfl blk843 rall_108

theorem rall_106 : (List.range' 836 594).all (fun k => Qc k && Qs k) = true :=
  all_split 836 7 587 843 594 rfl rfl blk836 rall_107

theorem rall_105 : (List.range' 830 600).all (fun k => Qc k && Qs k) = true :=
  all_split 830 6 594 836 600 rfl rfl blk830 rall_106

theorem rall_104 : (List.range' 823 607).all (fun k => Qc k && Qs k) = true :=
  all_split 823 7 600 830 607 rfl rfl blk823 rall_105

theorem rall_103 : (List.range' 809 621).all (fun k => Qc k && Qs k) = true :=
  all_split 809 14 607 823 621 rfl rfl blk809 rall_104

theorem rall_102 : (List.range' 801 629).all (fun k => Qc k && Qs k) = true :=
  all_split 801 8 621 809 629 rfl rfl blk801 rall_103

theorem rall_101 : (List.range' 792 638).all (fun k => Qc k && Qs k) = true :=
  all_split 792 9 629 801 638 rfl rfl blk792 rall_102

theorem rall_100 : (List.range' 779 651).all (fun k => Qc k && Qs k) = true :=
  all_split 779 13 638 792 651 rfl rfl blk779 rall_101

theorem rall_99 : (List.range' 758 672).all (fun k => Qc k && Qs k) = true :=
  all_split 758 21 651 779 672 rfl rfl blk758 rall_100

theorem rall_98 : (List.range' 744 686).all (fun k => Qc k && Qs k) = true :=
  all_split 744 14 672 758 686 rfl rfl blk744 rall_99

theorem rall_97 : (List.range' 730 700).all (fun k => Qc k && Qs k) = true :=
  all_split 730 14 686 744 700 rfl rfl blk730 rall_98

theorem rall_96 : (List.range' 713 717).all (fun k => Qc k && Qs k) = true :=
  all_split 713 17 700 730 717 rfl rfl blk713 rall_97

theorem rall_95 : (List.range' 703 727).all (fun k => Qc k && Qs k) = true :=
  all_split 703 10 717 713 727 rfl rfl blk703 rall_96

theorem rall_94 : (List.range' 692 738).all (fun k => Qc k && Qs k) = true :=
  all_split 692 11 727 703 738 rfl rfl blk692 rall_95

theorem rall_93 : (List.range' 681 749).all (fun k => Qc k && Qs k) = true :=
  all_split 681 11 738 692 749 rfl rfl blk681 rall_94

theorem rall_92 : (List.range' 670 760).all (fun k => Qc k && Qs k) = true :=
  all_split 670 11 749 681 760 rfl rfl blk670 rall_93

theorem rall_91 : (List.range' 657 773).all (fun k => Qc k && Qs k) = true :=
  all_split 657 13 760 670 773 rfl rfl blk657 rall_92

theorem rall_90 : (List.range' 646 784).all (fun k => Qc k && Qs k) = true :=
  all_split 646 11 773 657 784 rfl rfl blk646 rall_91

theorem rall_89 : (List.range' 637 793).all (fun k => Qc k && Qs k) = true :=
  all_split 637 9 784 646 793 rfl rfl blk637 rall_90

theorem rall_88 : (List.range' 628 802).all (fun k => Qc k && Qs k) = true :=
  all_split 628 9 793 637 802 rfl rfl blk628 rall_89

theorem rall_87 : (List.range' 616 814).all (fun k => Qc k && Qs k) = true :=
  all_split 616 12 802 628 814 rfl rfl blk616 rall_88

theorem rall_86 : (List.range' 607 823).all (fun k => Qc k && Qs k) = true :=
  all_split 607 9 814 616 823 rfl rfl blk607 rall_87

theorem rall_85 : (List.range' 601 829).all (fun k => Qc k && Qs k) = true :=
  all_split 601 6 823 607 829 rfl rfl blk601 rall_86

theorem rall_84 : (List.range' 592 838).all (fun k => Qc k && Qs k) = true :=
  all_split 592 9 829 601 838 rfl rfl blk592 rall_85

theorem rall_83 : (List.range' 582 848).all (fun k => Qc k && Qs k) = true :=
  all_split 582 10 838 592 848 rfl rfl blk582 rall_84

theorem rall_82 : (List.range' 568 862).all (fun k => Qc k && Qs k) = true :=
  all_split 568 14 848 582 862 rfl rfl blk568 rall_83

theorem rall_81 : (List.range' 557 873).all (fun k => Qc k && Qs k) = true :=
  all_split 557 11 862 568 873 rfl rfl blk557 rall_82

theorem rall_80 : (List.range' 544 886).all (fun k => Qc k && Qs k) = true :=
  all_split 544 13 873 557 886 rfl rfl blk544 rall_81

theorem rall_79 : (List.range' 530 900).all (fun k => Qc k && Qs k) = true :=
  all_split 530 14 886 544 900 rfl rfl blk530 rall_80

theorem rall_78 : (List.range' 517 913).all (fun k => Qc k && Qs k) = true :=
  all_split 517 13 900 530 913 rfl rfl blk517 rall_79

theorem rall_77 : (List.range' 509 921).all (fun k => Qc k && Qs k) = true :=
  all_split 509 8 913 517 921 rfl rfl blk509 rall_78

theorem rall_76 : (List.range' 492 938).all (fun k => Qc k && Qs k) = true :=
  all_split 492 17 921 509 938 rfl rfl blk492 rall_77

theorem rall_75 : (List.range' 475 955).all (fun k => Qc k && Qs k) = true :=
  all_split 475 17 938 492 955 rfl rfl blk475 rall_76

theorem rall_74 : (List.range' 462 968).all (fun k => Qc k && Qs k) = true :=
  all_split 462 13 955 475 968 rfl rfl blk462 rall_75

theorem rall_73 : (List.range' 448 982).all (fun k => Qc k && Qs k) = true :=
  all_split 448 14 968 462 982 rfl rfl blk448 rall_74

theorem rall_72 : (List.range' 433 997).all (fun k => Qc k && Qs k) = true :=
  all_split 433 15 982 448 997 rfl rfl blk433 rall_73

theorem rall_71 : (List.range' 421 1009).all (fun k => Qc k && Qs k) = true :=
  all_split 421 12 997 433 1009 rfl rfl blk421 rall_72

theorem rall_70 : (List.range' 407 1023).all (fun k => Qc k && Qs k) = true :=
  all_split 407 14 1009 421 1023 rfl rfl blk407 rall_71

theorem rall_69 : (List.range' 395 1035).all (fun k => Qc k && Qs k) = true :=
  all_split 395 12 1023 407 1035 rfl rfl blk395 rall_70

theorem rall_68 : (List.range' 380 1050).all (fun k => Qc k && Qs k) = true :=
  all_split 380 15 1035 395 1050 rfl rfl blk380 rall_69

theorem rall_67 : (List.range' 366 1064).all (fun k => Qc k && Qs k) = true :=
  all_split 366 14 1050 380 1064 rfl rfl blk366 rall_68

theorem rall_66 : (List.range' 353 1077).all (fun k => Qc k && Qs k) = true :=
  all_split 353 13 1064 366 1077 rfl rfl blk353 rall_67

theorem rall_65 : (List.range' 346 1084).all (fun k => Qc k && Qs k) = true :=
  all_split 346 7 1077 353 1084 rfl rfl blk346 rall_66

theorem rall_64 : (List.range' 337 1093).all (fun k => Qc k && Qs k) = true :=
  all_split 337 9 1084 346 1093 rfl rfl blk337 rall_65

theorem rall_63 : (List.range' 315 1115).all (fun k => Qc k && Qs k) = true :=
  all_split 315 22 1093 337 1115 rfl rfl blk315 rall_64

theorem rall_62 : (List.range' 296 1134).all (fun k => Qc k && Qs k) = true :=
  all_split 296 19 1115 315 1134 rfl rfl blk296 rall_63

theorem rall_61 : (List.range' 283 1147).all (fun k => Qc k && Qs k) = true :=
  all_split 283 13 1134 296 1147 rfl rfl blk283 rall_62

theorem rall_60 : (List.range' 267 1163).all (fun k => Qc k && Qs k) = true :=
  all_split 267 16 1147 283 1163 rfl rfl blk267 rall_61

theorem rall_59 : (List.range' 259 1171).all (fun k => Qc k && Qs k) = true :=
  all_split 259 8 1163 267 1171 rfl rfl blk259 rall_60

theorem rall_58 : (List.range' 246 1184).all (fun k => Qc k && Qs k) = true :=
  all_split 246 13 1171 259 1184 rfl rfl blk246 rall_59

theorem rall_57 : (List.range' 238 1192).all (fun k => Qc k && Qs k) = true :=
  all_split 238 8 1184 246 1192 rfl rfl blk238 rall_58

theorem rall_56 : (List.range' 230 1200).all (fun k => Qc k && Qs k) = true :=
  all_split 230 8 1192 238 1200 rfl rfl blk230 rall_57

theorem rall_55 : (List.range' 223 1207).all (fun k => Qc k && Qs k) = true :=
  all_split 223 7 1200 230 1207 rfl rfl blk223 rall_56

theorem rall_54 : (List.range' 212 1218).all (fun k => Qc k && Qs k) = true :=
  all_split 212 11 1207 223 1218 rfl rfl blk212 rall_55

theorem rall_53 : (List.range' 203 1227).all (fun k => Qc k && Qs k) = true :=
  all_split 203 9 1218 212 1227 rfl rfl blk203 rall_54

theorem rall_52 : (List.range' 193 1237).all (fun k => Qc k && Qs k) = true :=
  all_split 193 10 1227 203 1237 rfl rfl blk193 rall_53

theorem rall_51 : (List.range' 183 1247).all (fun k => Qc k && Qs k) = true :=
  all_split 183 10 1237 193 1247 rfl rfl blk183 rall_52

theorem rall_50 : (List.range' 166 1264).all (fun k => Qc k && Qs k) = true :=
  all_split 166 17 1247 183 1264 rfl rfl blk166 rall_51

theorem rall_49 : (List.range' 156 1274).all (fun k => Qc k && Qs k) = true :=
  all_split 156 10 1264 166 1274 rfl rfl blk156 rall_50

theorem rall_48 : (List.range' 148 1282).all (fun k => Qc k && Qs k) = true :=
  all_split 148 8 1274 156 1282 rfl rfl blk148 rall_49

theorem rall_47 : (List.range' 140 1290).all (fun k => Qc k && Qs k) = true :=
  all_split 140 8 1282 148 1290 rfl rfl blk140 rall_48

theorem rall_46 : (List.range' 127 1303).all (fun k => Qc k && Qs k) = true :=
  all_split 127 13 1290 140 1303 rfl rfl blk127 rall_47

theorem rall_45 : (List.range' 113 1317).all (fun k => Qc k && Qs k) = true :=
  all_split 113 14 1303 127 1317 rfl rfl blk113 rall_46

theorem rall_44 : (List.range' 104 1326).all (fun k => Qc k && Qs k) = true :=
  all_split 104 9 1317 113 1326 rfl rfl blk104 rall_45

theorem rall_43 : (List.range' 96 1334).all (fun k => Qc k && Qs k) = true :=
  all_split 96 8 1326 104 1334 rfl rfl blk96 rall_44

theorem rall_42 : (List.range' 89 1341).all (fun k => Qc k && Qs k) = true :=
  all_split 89 7 1334 96 1341 rfl rfl blk89 rall_43

theorem rall_41 : (List.range' 80 1350).all (fun k => Qc k && Qs k) = true :=
  all_split 80 9 1341 89 1350 rfl rfl blk80 rall_42

theorem rall_40 : (List.range' 70 1360).all (fun k => Qc k && Qs k) = true :=
  all_split 70 10 1350 80 1360 rfl rfl blk70 rall_41

theorem rall_39 : (List.range' 66 1364).all (fun k => Qc k && Qs k) = true :=
  all_split 66 4 1360 70 1364 rfl rfl blk66 rall_40

theorem rall_38 : (List.range' 63 1367).all (fun k => Qc k && Qs k) = true :=
  all_split 63 3 1364 66 1367 rfl rfl blk63 rall_39

theorem rall_37 : (List.range' 59 1371).all (fun k => Qc k && Qs k) = true :=
  all_split 59 4 1367 63 1371 rfl rfl blk59 rall_38

theorem rall_36 : (List.range' 56 1374).all (fun k => Qc k && Qs k) = true :=
  all_split 56 3 1371 59 1374 rfl rfl blk56 rall_37

theorem rall_35 : (List.range' 53 1377).all (fun k => Qc k && Qs k) = true :=
  all_split 53 3 1374 56 1377 rfl rfl blk53 rall_36

theorem rall_34 : (List.range' 50 1380).all (fun k => Qc k && Qs k) = true :=
  all_split 50 3 1377 53 1380 rfl rfl blk50 rall_35

theorem rall_33 : (List.range' 47 1383).all (fun k => Qc k && Qs k) = true :=
  all_split 47 3 1380 50 1383 rfl rfl blk47 rall_34

theorem rall_32 : (List.range' 45 1385).all (fun k => Qc k && Qs k) = true :=
  all_split 45 2 1383 47 1385 rfl rfl blk45 rall_33

theorem rall_31 : (List.range' 42 1388).all (fun k => Qc k && Qs k) = true :=
  all_split 42 3 1385 45 1388 rfl rfl blk42 rall_32

theorem rall_30 : (List.range' 39 1391).all (fun k => Qc k && Qs k) = true :=
  all_split 39 3 1388 42 1391 rfl rfl blk39 rall_31

theorem rall_29 : (List.range' 36 1394).all (fun k => Qc k && Qs k) = true :=
  all_split 36 3 1391 39 1394 rfl rfl blk36 rall_30

theorem rall_28 : (List.range' 34 1396).all (fun k => Qc k && Qs k) = true :=
  all_split 34 2 1394 36 1396 rfl rfl blk34 rall_29

theorem rall_27 : (List.range' 33 1397).all (fun k => Qc k && Qs k) = true :=
  all_split 33 1 1396 34 1397 rfl rfl blk33 rall_28

theorem rall_26 : (List.range' 32 1398).all (fun k => Qc k && Qs k) = true :=
  all_split 32 1 1397 33 1398 rfl rfl blk32 rall_27

theorem rall_25 : (List.range' 31 1399).all (fun k => Qc k && Qs k) = true :=
  all_split 31 1 1398 32 1399 rfl rfl blk31 rall_26

theorem rall_24 : (List.range' 30 1400).all (fun k => Qc k && Qs k) = true :=
  all_split 30 1 1399 31 1400 rfl rfl blk30 rall_25

theorem rall_23 : (List.range' 29 1401).all (fun k => Qc k && Qs k) = true :=
  all_split 29 1 1400 30 1401 rfl rfl blk29 rall_24

theorem rall_22 : (List.range' 27 1403).all (fun k => Qc k && Qs k) = true :=
  all_split 27 2 1401 29 1403 rfl rfl blk27 rall_23

theorem rall_21 : (List.range' 26 1404).all (fun k => Qc k && Qs k) = true :=
  all_split 26 1 1403 27 1404 rfl rfl blk26 rall_22

theorem rall_20 : (List.range' 25 1405).all (fun k => Qc k && Qs k) = true :=
  all_split 25 1 1404 26 1405 rfl rfl blk25 rall_21

theorem rall_19 : (List.range' 23 1407).all (fun k => Qc k && Qs k) = true :=
  all_split 23 2 1405 25 1407 rfl rfl blk23 rall_20

theorem rall_18 : (List.range' 21 1409).all (fun k => Qc k && Qs k) = true :=
  all_split 21 2 1407 23 1409 rfl rfl blk21 rall_19

theorem rall_17 : (List.range' 20 1410).all (fun k => Qc k && Qs k) = true :=
  all_split 20 1 1409 21 1410 rfl rfl blk20 rall_18

theorem rall_16 : (List.range' 19 1411).all (fun k => Qc k && Qs k) = true :=
  all_split 19 1 1410 20 1411 rfl rfl blk19 rall_17

theorem rall_15 : (List.range' 18 1412).all (fun k => Qc k && Qs k) = true :=
  all_split 18 1 1411 19 1412 rfl rfl blk18 rall_16

theorem rall_14 : (List.range' 17 1413).all (fun k => Qc k && Qs k) = true :=
  all_split 17 1 1412 18 1413 rfl rfl blk17 rall_15

theorem rall_13 : (List.range' 16 1414).all (fun k => Qc k && Qs k) = true :=
  all_split 16 1 1413 17 1414 rfl rfl blk16 rall_14

theorem rall_12 : (List.range' 14 1416).all (fun k => Qc k && Qs k) = true :=
  all_split 14 2 1414 16 1416 rfl rfl blk14 rall_13

theorem rall_11 : (List.range' 13 1417).all (fun k => Qc k && Qs k) = true :=
  all_split 13 1 1416 14 1417 rfl rfl blk13 rall_12

theorem rall_10 : (List.range' 11 1419).all (fun k => Qc k && Qs k) = true :=
  all_split 11 2 1417 13 1419 rfl rfl blk11 rall_11

theorem rall_9 : (List.range' 10 1420).all (fun k => Qc k && Qs k) = true :=
  all_split 10 1 1419 11 1420 rfl rfl blk10 rall_10

theorem rall_8 : (List.range' 9 1421).all (fun k => Qc k && Qs k) = true :=
  all_split 9 1 1420 10 1421 rfl rfl blk9 rall_9

theorem rall_7 : (List.range' 8 1422).all (fun k => Qc k && Qs k) = true :=
  all_split 8 1 1421 9 1422 rfl rfl blk8 rall_8

theorem rall_6 : (List.range' 7 1423).all (fun k => Qc k && Qs k) = true :=
  all_split 7 1 1422 8 1423 rfl rfl blk7 rall_7

theorem rall_5 : (List.range' 6 1424).all (fun k => Qc k && Qs k) = true :=
  all_split 6 1 1423 7 1424 rfl rfl blk6 rall_6

theorem rall_4 : (List.range' 4 1426).all (fun k => Qc k && Qs k) = true :=
  all_split 4 2 1424 6 1426 rfl rfl blk4 rall_5

theorem rall_3 : (List.range' 3 1427).all (fun k => Qc k && Qs k) = true :=
  all_split 3 1 1426 4 1427 rfl rfl blk3 rall_4

theorem rall_2 : (List.range' 2 1428).all (fun k => Qc k && Qs k) = true :=
  all_split 2 1 1427 3 1428 rfl rfl blk2 rall_3

theorem rall_1 : (List.range' 1 1429).all (fun k => Qc k && Qs k) = true :=
  all_split 1 1 1428 2 1429 rfl rfl blk1 rall_2

theorem rall_0 : (List.range' 0 1430).all (fun k => Qc k && Qs k) = true :=
  all_split 0 1 1429 1 1430 rfl rfl blk0 rall_1

theorem labels_all :
    ∀ k < 1430, LabelCoverOK Ten.L fun i => G10.RL.getD k 0 / 2 ^ (10 * (i : ℕ)) % 2 ^ 10 :=
  labels_of_all rall_0

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
