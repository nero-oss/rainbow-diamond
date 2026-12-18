import Conjectures.ArxivProblems.RainbowDiamond.Averaging
import Conjectures.ArxivProblems.RainbowDiamond.BlockGram
import Conjectures.ArxivProblems.RainbowDiamond.Setup
import Conjectures.ArxivProblems.RainbowDiamond.Symmetrization

/-
Barycentric certificate for block region 2.
Mark 0 denotes a nonneighbor, 1 a closed neighbor outside T, 2 an edge of
T outside X and 3 an edge of X. The penalties vanish on the graph.
The matrices and the linear multipliers are explicit and each monomial
coefficient of the symmetrized bound is checked in the kernel.
-/

/- RdTTable2 -/

section

namespace RD.TC.R2
def b15 : ℕ := 32083902169185
def b16 : ℕ := 504204633673322
def b17 : ℕ := 2682463370176468
def b18 : ℕ := 2053767620344167
def b21 (p : ℕ) : ℕ := (0x783acbceb1193000000000000000002a4bde332aab7000000000000000 >>> (60 * p)) % 1152921504606846976
def b22 (p : ℕ) : ℕ := (0xcd9dc8512612000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def b23 (p : ℕ) : ℕ := (0x500c6136ec1aa000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def b24 (p : ℕ) : ℕ := (0x7046c9a653f700015d763793354c00000000000000000016ef873a08af >>> (60 * p)) % 1152921504606846976
def b25 (p : ℕ) : ℕ := (0xa619259868c3000329f1815976b000000000000000 >>> (60 * p)) % 1152921504606846976
def b30 (p : ℕ) : ℕ := (0x1bed7ed0645580022aa97b8e94db001880d7829bd31000108c07268ee600000000000000000057554a93dfdd0000d7878d7c154000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ce46fbf91951001a7d7a637ef0d000d6930f44ef0a00263c46dbe09c10000000000000000008533219a94710000262fc08b82d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000204c7f2e18d00031fb9a2ba26b000b5265f1d367100276a1777dd10100000000000000000000000000000000000000000000000046f82507fee5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008fcb756217454009a3188e7ef4a10000000000000000000000000000000000000000000000016d50053768e30000000000000000003795766ee5ed000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def b31 (p : ℕ) : ℕ := (0x3731df2fe46be00212fbb2938d5f002542e3814916e0020d68e6530ff4000000000000000000507c9d07bf8a0008196041d377600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000170c564a71138001b5c3ee0d28ff001121cbeae6f280034d87a84c4fd00000000000000000005f7dd2419838000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c224e269a367001859efc79cdb50020a60cd3bd53d0015b67128f730d0000000000000000001c1c0c1c9f9a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cba82f966be9004cffbdf6061b10000000000000000000000000000000000000000000000009cdd0994646c0000000000000000000000000000000000000000000000000000000000000001e78d9fb42710002446e01a0ab1000000000000000000000000000000000000000000000000008bf35ea6a2 >>> (60 * p)) % 1152921504606846976
def b32 (p : ℕ) : ℕ := (0x44e4bed216bd2004c1de2dad9e4c00492801130e2ad00363944e1bfc4f00000000000000000156ff60e29422002405af84b1320000000000000000000000000000000000000000000000001415151ec36750000000000000000000000000000000000000000000000000000000000000000000000000000021b1696ffcb4b001f80685f8976100239d7d73835cf005db960abbfc2000000000000000000045d2426630ab0000000000000000000000000000000000000000000000000000000000000003abfdfa20741000000000000000000000000000000000000000000000000000000000000000000000000000002003f3929b1840022b9dcba1c2d9002c988cf8fa7af004b0ad952eb20c00000000000000000077c25d0fb7c30008120d964c126000428940362d3600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa00ffded44de00a6156f7d22a710020fb07afec885000000000000000000000000000000000bfe74545ca680003dc5de958a34000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def h14 : ℕ := 84946171400295
def h15 : ℕ := 116332319329675
def h21 (p : ℕ) : ℕ := (0x11efbe2fcc260000000000000000000ae180001728 >>> (60 * p)) % 1152921504606846976
def h22 (p : ℕ) : ℕ := (0x161fc1cdc8e200000000000000000002eef9021f8c >>> (60 * p)) % 1152921504606846976
def i13 : ℕ := 1489976804891866
def i17 : ℕ := 85885444106440
def i18 : ℕ := 55091876994307
def i19 : ℕ := 93697549046852
def i23 (p : ℕ) : ℕ := (0xe6a2038bcce8000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def i24 (p : ℕ) : ℕ := (0x2c4cc2ba2ce80004677e29cde2c5000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def i25 (p : ℕ) : ℕ := (0x385abf43e9a50002f314971c5241000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def i30 (p : ℕ) : ℕ := (0x3cc663f2aa7d000891bad3bff0f00025dbe4c249f70000000000000000000000000000000003724dc0238490005828bb06deef0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c254e9b91460000cab1abe6e7e0008b2406712a02000000000000000000235d4a0d51230001dd9a822d7670005eb32343146b0000000000000000000000000000000000000000000000001f4e7862ce140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a44403aeb820013af7e7040f460000000000000000000635a2fc91490006d7208d880cd0010dbecb0e9c9700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020660e1c357e001e46d76e583860000000000000000000000000000000000000000000000011239e917123c0007561fbcfd4a2001513438cf0c6b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def i31 (p : ℕ) : ℕ := (0x1045ff0cd4a280010034fee1dc12000000000000000000000000000000000824fc01b75c90010179317edeea0000000000000000000000000000000000000000000000008196d91e56560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001443aee4a8f10000000000000000000000000000000000000000000000000000000000000000000000000000000f7ba7a5728b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ef5419f26d00087c3e95e97780000000000000000000796a1ff98890001254ef71236d000748f9ffc2a180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc2e20706020000000000000000000000000000000000000000000000000000000000000005efe3f491594000000000000000000e698a4b865c6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def i32 (p : ℕ) : ℕ := (0x10fd931607e630023972f02adb0a0018ceb60fcffcf000000000000000000000000000000001701dd9a07ab3002839ff1b799e7000000000000000000000000000000000000000000000001c52782115f300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b7a79baad240000000000000000000000000000000000000000000000000000000000000000000000000000001a6944ad78990000000000000000000000000000000000000000000000000000000000000000000000000000003ecb7ab5c49d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c04664b88d600084c89e0efb5c00000000000000000000000000000000000000000000000001b657a86176000000000000000000867281b734a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def m10 : ℕ := 295446941694
def m11 : ℕ := 656216332315
def m15 : ℕ := 350483531120
def m20 (p : ℕ) : ℕ := (0x136854624e000000be260381a0000004f984d02c000001576538efe >>> (60 * p)) % 1152921504606846976
def m21 (p : ℕ) : ℕ := (0x2be2d46b730000031c4111c4f000000ac3f73a420000026b8789964 >>> (60 * p)) % 1152921504606846976
def m22 (p : ℕ) : ℕ := (0x5b4f4f022400000461e3c86e60000017a088edcc00000316becfc6e >>> (60 * p)) % 1152921504606846976
def p10 : ℕ := 2658033540405816
def p11 : ℕ := 8446213913929062
def p12 : ℕ := 1997468560601958
def p13 : ℕ := 5900882767742337
def p20 (p : ℕ) : ℕ := (0x374828d559eda0026bba01e04772001788a87d08884003bcd32c48d476 >>> (60 * p)) % 1152921504606846976
def p21 (p : ℕ) : ℕ := (0x3d3bcd530951a005b5a06019feeb00171db4a9424f500718f3a7a46267 >>> (60 * p)) % 1152921504606846976
def p22 (p : ℕ) : ℕ := (0xd7e3119f6c42f00549a8fa4714c10035e72aff414f1007ed7f3659fc99 >>> (60 * p)) % 1152921504606846976
def p23 (p : ℕ) : ℕ := (0x26b104c975ce600253a074bc2e3c00160819c5d52d100266c07b897e2c >>> (60 * p)) % 1152921504606846976
def p24 (p : ℕ) : ℕ := (0xb1a127121f2f40042377e003653200341e7f3d28a58006752604114095 >>> (60 * p)) % 1152921504606846976
def p25 (p : ℕ) : ℕ := (0x9be8ade12e5dc002cd5760ec2218001b8e8ad9df1bc00429ce7c73b249 >>> (60 * p)) % 1152921504606846976
def p30 (p : ℕ) : ℕ := (0x5de7171ef5cd0000000000000000000000000000000000000000000000006e3fd6194c8400123543057f737000000000000000000000000000000000000000000000000c69a6c24a8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f60e0a6b60b0008e7e04fe1f17000000000000000000000000000000000000000000000000bed968081d990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fbc43b0b3a7 >>> (60 * p)) % 1152921504606846976
def p31 (p : ℕ) : ℕ := (0x3b1f5c9e334d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044cd55f1d4d50000fd3227b0cd6000000000000000000000000000000000447d80e8a4b7000ba45ea5e77fd000000000000000000000000000000000000000000000000786ff574acde000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000161f70c4167a00043ab69a1427b0000000000000000000000000000000000000000000000005148635c7d7c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000289e770e5258 >>> (60 * p)) % 1152921504606846976
def p32 (p : ℕ) : ℕ := (0x339432e86c720005452f31500460007b098971ea20000000000000000000000000000000000000000000000000fe388f32a2a0000000000000000000000000000000000000000000000000e9f63bef72b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f063924b6e900087d53cf91581000000000000000000000000000000000000000000000000ad230738171c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044540363b5e9 >>> (60 * p)) % 1152921504606846976
def q14 : ℕ := 470108381117870
def q15 : ℕ := 3687621288293133
def q16 : ℕ := 696675593745660
def q17 : ℕ := 7216836005508995
def q18 : ℕ := 9569862620590160
def q19 : ℕ := 3049702208826825
def q30 (p : ℕ) : ℕ := (0x1421ea1ab49d3001f5c58d06eea4000d27688431f82006e5ad0bf8f46d00000000000000000131795d0e6ad10000d623ff0b723008739368e5b1a9000000000000000000000000000000000265e9aba4be1000aa8fce010a590000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004bdaa701729c00000000000000000068b36d497b92000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def q31 (p : ℕ) : ℕ := (0x2219aa24bf1e300132d0e9d5752b001c6386e34ca6e00515226143bf190000000000000000008b6dbe38b803000a48692cd0b560041fb2d9929436000000000000000000000000000000000ae986d9287b300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017f3d9b8c8cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def q32 (p : ℕ) : ℕ := (0x20fe3f8172ea10027682a535edfd002c90ad382fee200785de567aabf50000000000000000008829421ce8d000207021323af0e00800df1c57821c000000000000000000000000000000001b0c37d8e40fa0026e8f6469db4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015366edc8553000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976

end RD.TC.R2

end

/- RdTNat2 -/

section

namespace RD.TC.R2

def pos20 (a : ℕ) : ℕ :=
  108120 * m20 a + p10

def neg20 (a : ℕ) : ℕ :=
  12 * p20 a

def pos21 (a : ℕ) : ℕ :=
  108120 * m21 a + 238020 * m20 a + p11

def neg21 (a : ℕ) : ℕ :=
  12 * p21 a + 10 * b21 a + 15 * p20 a + 720 * h21 a

def pos22 (a : ℕ) : ℕ :=
  108120 * m22 a + 216240 * m20 a + p12

def neg22 (a : ℕ) : ℕ :=
  12 * p22 a + 10 * b22 a + 15 * p20 a + 720 * h22 a

def pos23 (a : ℕ) : ℕ :=
  2 * i23 a + 238020 * m21 a + 129900 * m20 a + p13

def neg23 (a : ℕ) : ℕ :=
  12 * p23 a + 10 * b23 a + 15 * p21 a + 10 * b21 a + 1620 * h21 a + i13 * emptyPair a

def pos24 (a : ℕ) : ℕ :=
  2 * i24 a + 238020 * m22 a + 216240 * m21 a + 238020 * m20 a

def neg24 (a : ℕ) : ℕ :=
  12 * p24 a + 10 * b24 a + 15 * p22 a + 10 * b22 a + 15 * p21 a + 10 * b21 a + 1620 * h22 a + 1440 * h21 a + q14

def pos25 (a : ℕ) : ℕ :=
  2 * i25 a + 216240 * m22 a + 108120 * m20 a + b15 * bd a

def neg25 (a : ℕ) : ℕ :=
  12 * p25 a + 10 * b25 a + 15 * p22 a + 10 * b22 a + 1440 * h22 a + q15

def pos26 (a : ℕ) : ℕ :=
  129900 * m21 a + b16 * bd a

def neg26 (a : ℕ) : ℕ :=
  15 * p23 a + 10 * b23 a + 900 * h21 a + q16

def pos27 (a : ℕ) : ℕ :=
  2 * i23 a + 129900 * m22 a + 238020 * m21 a + b17 * bd a

def neg27 (a : ℕ) : ℕ :=
  15 * p24 a + 10 * b24 a + 15 * p23 a + 10 * b23 a + 900 * h22 a + 1620 * h21 a + q17 + i17 * emptyPair a

def pos28 (a : ℕ) : ℕ :=
  2 * i24 a + 238020 * m22 a + 108120 * m21 a + b18 * bd a

def neg28 (a : ℕ) : ℕ :=
  15 * p25 a + 10 * b25 a + 15 * p24 a + 10 * b24 a + 1620 * h22 a + 720 * h21 a + q18 + i18 * emptyPair a

def pos29 (a : ℕ) : ℕ :=
  2 * i25 a + 108120 * m22 a

def neg29 (a : ℕ) : ℕ :=
  15 * p25 a + 10 * b25 a + 720 * h22 a + q19 + i19 * emptyPair a

def pos30 (a b c : ℕ) : ℕ :=
  12 * q30 (c3 a b c) + 2 * i30 (c3 a b c) + p20 a + ZG.tm 2 1 0 0 a b + bad3 a b c

def neg30 (a b c : ℕ) : ℕ :=
  12 * p30 (c3 a b c) + 10 * b30 (c3 a b c) + 500 * m10 * mx c + ZG.tp 2 1 0 0 a b

def pos31 (a b c : ℕ) : ℕ :=
  12 * q31 (c3 a b c) + 2 * i31 (c3 a b c) + 15 * q30 (c3 a b c) + p21 a + b21 a * bd b + ZG.tm 2 1 0 1 a b + bad3 a b c

def neg31 (a b c : ℕ) : ℕ :=
  12 * p31 (c3 a b c) + 10 * b31 (c3 a b c) + 15 * p30 (c3 a b c) + 10 * b30 (c3 a b c) + 500 * m11 * mx c + ZG.tp 2 1 0 1 a b

def pos32 (a b c : ℕ) : ℕ :=
  12 * q32 (c3 a b c) + 2 * i32 (c3 a b c) + 15 * q30 (c3 a b c) + 2 * i30 (c3 a b c) + p22 a + b22 a * bd b + ZG.tm 2 1 0 2 a b + bad3 a b c

def neg32 (a b c : ℕ) : ℕ :=
  12 * p32 (c3 a b c) + 10 * b32 (c3 a b c) + 15 * p30 (c3 a b c) + 10 * b30 (c3 a b c) + ZG.tp 2 1 0 2 a b

def pos33 (a b c : ℕ) : ℕ :=
  15 * q31 (c3 a b c) + p23 a + b23 a * bd b + ZG.tm 2 1 0 3 a b + bad3 a b c

def neg33 (a b c : ℕ) : ℕ :=
  15 * p31 (c3 a b c) + 10 * b31 (c3 a b c) + i23 a * emptyPair b + ZG.tp 2 1 0 3 a b

def pos34 (a b c : ℕ) : ℕ :=
  15 * q32 (c3 a b c) + 15 * q31 (c3 a b c) + 2 * i31 (c3 a b c) + p24 a + b24 a * bd b + 8 * h14 * tt c + ZG.tm 2 1 0 4 a b + bad3 a b c

def neg34 (a b c : ℕ) : ℕ :=
  15 * p32 (c3 a b c) + 10 * b32 (c3 a b c) + 15 * p31 (c3 a b c) + 10 * b31 (c3 a b c) + i24 a * emptyPair b + ZG.tp 2 1 0 4 a b

def pos35 (a b c : ℕ) : ℕ :=
  15 * q32 (c3 a b c) + 2 * i32 (c3 a b c) + p25 a + b25 a * bd b + 8 * h15 * tt c + ZG.tm 2 1 0 5 a b + bad3 a b c

def neg35 (a b c : ℕ) : ℕ :=
  15 * p32 (c3 a b c) + 10 * b32 (c3 a b c) + i25 a * emptyPair b + 500 * m15 * mx c + ZG.tp 2 1 0 5 a b

def pos40 (a b c d e f : ℕ) : ℕ :=
  p30 (c3 a b c) + b30 (c3 a b c) * bd d + ZG.tm 2 2 a 0 (ext b c) (ext d e) + 7179294184709965 * bad4 a b c d e f

def neg40 (a b c d e f : ℕ) : ℕ :=
  q30 (c3 a b c) + i30 (c3 a b c) * emptyPair d + 500 * m20 a * mx f + ZG.tp 2 2 a 0 (ext b c) (ext d e)

def pos41 (a b c d e f : ℕ) : ℕ :=
  p31 (c3 a b c) + b31 (c3 a b c) * bd d + 8 * h21 a * tt f + ZG.tm 2 2 a 1 (ext b c) (ext d e) + 7179294184709965 * bad4 a b c d e f

def neg41 (a b c d e f : ℕ) : ℕ :=
  q31 (c3 a b c) + i31 (c3 a b c) * emptyPair d + 500 * m21 a * mx f + ZG.tp 2 2 a 1 (ext b c) (ext d e)

def pos42 (a b c d e f : ℕ) : ℕ :=
  p32 (c3 a b c) + b32 (c3 a b c) * bd d + 8 * h22 a * tt f + ZG.tm 2 2 a 2 (ext b c) (ext d e) + 7179294184709965 * bad4 a b c d e f

def neg42 (a b c d e f : ℕ) : ℕ :=
  q32 (c3 a b c) + i32 (c3 a b c) * emptyPair d + 500 * m22 a * mx f + ZG.tp 2 2 a 2 (ext b c) (ext d e)

end RD.TC.R2

end

/- RdTPoly2 -/

section

namespace RD.TC.R2
noncomputable section

def coefN (x y z : ℝ) : ℕ → ℕ → ℝ
  | 1, _ => (x * x * x) * ((p10 : ℝ) - (0 : ℝ)) + (x * x * y) * ((p11 : ℝ) - (0 : ℝ)) + (x * x * z) * ((p12 : ℝ) - (0 : ℝ)) + (x * y * y) * ((p13 : ℝ) - (0 : ℝ)) + (x * y * z) * ((0 : ℝ) - (q14 : ℝ)) + (x * z * z) * ((0 : ℝ) - (q15 : ℝ)) + (y * y * y) * ((0 : ℝ) - (q16 : ℝ)) + (y * y * z) * ((0 : ℝ) - (q17 : ℝ)) + (y * z * z) * ((0 : ℝ) - (q18 : ℝ)) + (z * z * z) * ((0 : ℝ) - (q19 : ℝ))
  | 2, p => (x * x) * ((p20 p : ℝ) - (0 : ℝ)) + (x * y) * ((p21 p : ℝ) - (0 : ℝ)) + (x * z) * ((p22 p : ℝ) - (0 : ℝ)) + (y * y) * ((p23 p : ℝ) - (0 : ℝ)) + (y * z) * ((p24 p : ℝ) - (0 : ℝ)) + (z * z) * ((p25 p : ℝ) - (0 : ℝ))
  | 3, p => (x) * ((p30 p : ℝ) - (q30 p : ℝ)) + (y) * ((p31 p : ℝ) - (q31 p : ℝ)) + (z) * ((p32 p : ℝ) - (q32 p : ℝ))
  | _, _ => 0

def coefB (x y z : ℝ) : ℕ → ℕ → ℝ
  | 1, _ => (x * z * z) * (b15 : ℝ) + (y * y * y) * (b16 : ℝ) + (y * y * z) * (b17 : ℝ) + (y * z * z) * (b18 : ℝ)
  | 2, p => (x * y) * (b21 p : ℝ) + (x * z) * (b22 p : ℝ) + (y * y) * (b23 p : ℝ) + (y * z) * (b24 p : ℝ) + (z * z) * (b25 p : ℝ)
  | 3, p => (x) * (b30 p : ℝ) + (y) * (b31 p : ℝ) + (z) * (b32 p : ℝ)
  | _, _ => 0

def coefI (x y z : ℝ) : ℕ → ℕ → ℝ
  | 1, _ => (x * y * y) * (i13 : ℝ) + (y * y * z) * (i17 : ℝ) + (y * z * z) * (i18 : ℝ) + (z * z * z) * (i19 : ℝ)
  | 2, p => (y * y) * (i23 p : ℝ) + (y * z) * (i24 p : ℝ) + (z * z) * (i25 p : ℝ)
  | 3, p => (x) * (i30 p : ℝ) + (y) * (i31 p : ℝ) + (z) * (i32 p : ℝ)
  | _, _ => 0

def coefH (x y z : ℝ) : ℕ → ℕ → ℝ
  | 1, _ => (y * z) * (h14 : ℝ) + (z * z) * (h15 : ℝ)
  | 2, p => (y) * (h21 p : ℝ) + (z) * (h22 p : ℝ)
  | _, _ => 0

def coefC (x y z : ℝ) : ℕ → ℕ → ℝ
  | _, _ => 0

def coefM (x y z : ℝ) : ℕ → ℕ → ℝ
  | 1, _ => (x * x) * (m10 : ℝ) + (x * y) * (m11 : ℝ) + (z * z) * (m15 : ℝ)
  | 2, p => (x) * (m20 p : ℝ) + (y) * (m21 p : ℝ) + (z) * (m22 p : ℝ)
  | _, _ => 0

def wt (x y z : ℝ) : Weights where
  N := coefN x y z
  B := coefB x y z
  I := coefI x y z
  H := coefH x y z
  C := coefC x y z
  M := coefM x y z
  Z1 a b := (x * x) * ((ZG.tp 2 1 0 0 a b : ℝ) - ZG.tm 2 1 0 0 a b) +
    (x * y) * ((ZG.tp 2 1 0 1 a b : ℝ) - ZG.tm 2 1 0 1 a b) +
    (x * z) * ((ZG.tp 2 1 0 2 a b : ℝ) - ZG.tm 2 1 0 2 a b) +
    (y * y) * ((ZG.tp 2 1 0 3 a b : ℝ) - ZG.tm 2 1 0 3 a b) +
    (y * z) * ((ZG.tp 2 1 0 4 a b : ℝ) - ZG.tm 2 1 0 4 a b) +
    (z * z) * ((ZG.tp 2 1 0 5 a b : ℝ) - ZG.tm 2 1 0 5 a b)
  Z2 p a b := (x) * ((ZG.tp 2 2 p 0 a b : ℝ) - ZG.tm 2 2 p 0 a b) +
    (y) * ((ZG.tp 2 2 p 1 a b : ℝ) - ZG.tm 2 2 p 1 a b) +
    (z) * ((ZG.tp 2 2 p 2 a b : ℝ) - ZG.tm 2 2 p 2 a b)
  P3 := 1 * ((x * x) + (x * y) + (x * z) + (y * y) + (y * z) + (z * z))
  P4 := 7179294184709965 * ((x) + (y) + (z))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem eq1 (x y z : ℝ) :
    hr1 (wt x y z) (8 * x + 10 * y + 8 * z) (12 * x + 15 * y + 15 * z) (2 * x + 2 * z) =
    47320851085488 * (x * x * x * x) + 47320838667696 * (x * x * x * y) + 47320838599824 * (x * x * x * z) + 47320831606658 * (x * x * y * y) + 47320809038220 * (x * x * y * z) + 47320832080056 * (x * x * z * z) + 47320839798145 * (x * y * y * y) + 47320812111267 * (x * y * y * z) + 47320813683959 * (x * y * z * z) + 47320841377549 * (x * z * z * z) + 5408087569451680 * (y * y * y * y) + 10384439690056425 * (y * y * y * z) + 7825866001796455 * (y * y * z * z) + 2668469346698219 * (y * z * z * z) + 67937697824479 * (z * z * z * z) := by
  simp only [hr1, wt, hbase, hbase2, coefN, coefB, coefI, coefH, coefC, coefM, b15, b16, b17, b18, h14, h15, i13, i17, i18, i19, m10, m11, m15, p10, p11, p12, p13, q14, q15, q16, q17, q18, q19, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem eq2 (x y z : ℝ) :
    hr2 (wt x y z) (8 * x + 10 * y + 8 * z) (12 * x + 15 * y + 15 * z) (2 * x + 2 * z) =
    (x * x * x) • sub2 pos20 neg20 + (x * x * y) • sub2 pos21 neg21 + (x * x * z) • sub2 pos22 neg22 + (x * y * y) • sub2 pos23 neg23 + (x * y * z) • sub2 pos24 neg24 + (x * z * z) • sub2 pos25 neg25 + (y * y * y) • sub2 pos26 neg26 + (y * y * z) • sub2 pos27 neg27 + (y * z * z) • sub2 pos28 neg28 + (z * z * z) • sub2 pos29 neg29 := by
  funext a
  simp only [hr2, wt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub2, pos20, neg20, pos21, neg21, pos22, neg22, pos23, neg23, pos24, neg24, pos25, neg25, pos26, neg26, pos27, neg27, pos28, neg28, pos29, neg29, hbase, hbase2, one, coefN, coefB, coefI, coefH, coefC, coefM, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem eq3 (x y z : ℝ) :
    hr3 (wt x y z) (8 * x + 10 * y + 8 * z) (12 * x + 15 * y + 15 * z) (2 * x + 2 * z) =
    (x * x) • sub3 pos30 neg30 + (x * y) • sub3 pos31 neg31 + (x * z) • sub3 pos32 neg32 + (y * y) • sub3 pos33 neg33 + (y * z) • sub3 pos34 neg34 + (z * z) • sub3 pos35 neg35 := by
  funext a b c
  simp only [hr3, wt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub3, pos30, neg30, pos31, neg31, pos32, neg32, pos33, neg33, pos34, neg34, pos35, neg35, hbase, one, two, coefN, coefB, coefI, coefH, coefC, coefM, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem eq4 (x y z : ℝ) :
    r4 (wt x y z) =
    (x) • sub4 pos40 neg40 + (y) • sub4 pos41 neg41 + (z) • sub4 pos42 neg42 := by
  funext a b c d e f
  simp only [r4, wt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub4, pos40, neg40, pos41, neg41, pos42, neg42, one, two, coefN, coefB, coefI, coefH, coefC, coefM, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

end
end RD.TC.R2

end

/- RdTChecks2 -/

section

namespace RD.TC.R2

set_option maxHeartbeats 100000000 in
theorem verify20 : check2 4 pos20 neg20 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify21 : check2 4 pos21 neg21 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify22 : check2 4 pos22 neg22 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify23 : check2 4 pos23 neg23 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify24 : check2 4 pos24 neg24 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify25 : check2 4 pos25 neg25 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify26 : check2 4 pos26 neg26 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify27 : check2 4 pos27 neg27 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify28 : check2 4 pos28 neg28 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify29 : check2 4 pos29 neg29 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify30 : check3 4 pos30 neg30 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify31 : check3 4 pos31 neg31 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify32 : check3 4 pos32 neg32 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify33 : check3 4 pos33 neg33 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify34 : check3 4 pos34 neg34 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify35 : check3 4 pos35 neg35 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify40 : check4 4 pos40 neg40 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify41 : check4 4 pos41 neg41 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem verify42 : check4 4 pos42 neg42 = true := by decide +kernel

end RD.TC.R2

end

/- RdTValid2 -/

section

namespace RD.TC.R2

set_option maxHeartbeats 4000000 in
theorem valid (d n : ℕ) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : (d:ℝ) = (8 * x + 10 * y + 8 * z)) (hn : (n:ℝ) = (12 * x + 15 * y + 15 * z)) (hu : (1:ℝ) = (2 * x + 2 * z))
     :
    Valid (wt x y z) d n := by
  constructor
  · intro k p
    rcases k with _|(_|(_|(_|k))) <;> simp only [wt, coefB] <;> first | positivity | exact le_rfl
  · intro k p
    rcases k with _|(_|(_|(_|k))) <;> simp only [wt, coefI] <;> first | positivity | exact le_rfl
  · intro k p
    rcases k with _|(_|(_|(_|k))) <;> simp only [wt, coefH] <;> first | positivity | exact le_rfl
  · intro k p; exact le_rfl
  · intro k p
    rcases k with _|(_|(_|(_|k))) <;> simp only [wt, coefM] <;> first | positivity | exact le_rfl
  · exact .inr (fun _ _ => rfl)
  · simp only [wt]
    apply Gram.add
    apply Gram.add
    apply Gram.add
    apply Gram.add
    apply Gram.add
    · exact Gram.smul (A := fun a b => (ZG.tp 2 1 0 0 a b : ℝ) - ZG.tm 2 1 0 0 a b)
        (ZG.tgram1 2 0) (t := (x * x)) (by positivity)
    · exact Gram.smul (A := fun a b => (ZG.tp 2 1 0 1 a b : ℝ) - ZG.tm 2 1 0 1 a b)
        (ZG.tgram1 2 1) (t := (x * y)) (by positivity)
    · exact Gram.smul (A := fun a b => (ZG.tp 2 1 0 2 a b : ℝ) - ZG.tm 2 1 0 2 a b)
        (ZG.tgram1 2 2) (t := (x * z)) (by positivity)
    · exact Gram.smul (A := fun a b => (ZG.tp 2 1 0 3 a b : ℝ) - ZG.tm 2 1 0 3 a b)
        (ZG.tgram1 2 3) (t := (y * y)) (by positivity)
    · exact Gram.smul (A := fun a b => (ZG.tp 2 1 0 4 a b : ℝ) - ZG.tm 2 1 0 4 a b)
        (ZG.tgram1 2 4) (t := (y * z)) (by positivity)
    · exact Gram.smul (A := fun a b => (ZG.tp 2 1 0 5 a b : ℝ) - ZG.tm 2 1 0 5 a b)
        (ZG.tgram1 2 5) (t := (z * z)) (by positivity)
  · intro p
    simp only [wt]
    apply Gram.add
    apply Gram.add
    · exact Gram.smul (A := fun a b => (ZG.tp 2 2 p 0 a b : ℝ) - ZG.tm 2 2 p 0 a b)
        (ZG.tgram2 2 p 0) (t := (x)) (by positivity)
    · exact Gram.smul (A := fun a b => (ZG.tp 2 2 p 1 a b : ℝ) - ZG.tm 2 2 p 1 a b)
        (ZG.tgram2 2 p 1) (t := (y)) (by positivity)
    · exact Gram.smul (A := fun a b => (ZG.tp 2 2 p 2 a b : ℝ) - ZG.tm 2 2 p 2 a b)
        (ZG.tgram2 2 p 2) (t := (z)) (by positivity)
  · rw [hom1, hs, hn, hu, eq1]
    by_cases hx0 : 0 < x
    · positivity
    · have hz0 : 0 < z := by linarith
      positivity
  · rw [hom2, hs, hn, hu, eq2]
    apply Good2.add
    apply Good2.add
    apply Good2.add
    apply Good2.add
    apply Good2.add
    apply Good2.add
    apply Good2.add
    apply Good2.add
    apply Good2.add
    · exact Good2.smul (good2_check (by decide) verify20) (t := (x * x * x)) (by positivity)
    · exact Good2.smul (good2_check (by decide) verify21) (t := (x * x * y)) (by positivity)
    · exact Good2.smul (good2_check (by decide) verify22) (t := (x * x * z)) (by positivity)
    · exact Good2.smul (good2_check (by decide) verify23) (t := (x * y * y)) (by positivity)
    · exact Good2.smul (good2_check (by decide) verify24) (t := (x * y * z)) (by positivity)
    · exact Good2.smul (good2_check (by decide) verify25) (t := (x * z * z)) (by positivity)
    · exact Good2.smul (good2_check (by decide) verify26) (t := (y * y * y)) (by positivity)
    · exact Good2.smul (good2_check (by decide) verify27) (t := (y * y * z)) (by positivity)
    · exact Good2.smul (good2_check (by decide) verify28) (t := (y * z * z)) (by positivity)
    · exact Good2.smul (good2_check (by decide) verify29) (t := (z * z * z)) (by positivity)
  · rw [hom3, hs, hn, hu, eq3]
    apply Good3.add
    apply Good3.add
    apply Good3.add
    apply Good3.add
    apply Good3.add
    · exact Good3.smul (good3_check (by decide) verify30) (t := (x * x)) (by positivity)
    · exact Good3.smul (good3_check (by decide) verify31) (t := (x * y)) (by positivity)
    · exact Good3.smul (good3_check (by decide) verify32) (t := (x * z)) (by positivity)
    · exact Good3.smul (good3_check (by decide) verify33) (t := (y * y)) (by positivity)
    · exact Good3.smul (good3_check (by decide) verify34) (t := (y * z)) (by positivity)
    · exact Good3.smul (good3_check (by decide) verify35) (t := (z * z)) (by positivity)
  · rw [eq4]
    apply Good4.add
    apply Good4.add
    · exact Good4.smul (good4_check (by decide) verify40) (t := (x)) (by positivity)
    · exact Good4.smul (good4_check (by decide) verify41) (t := (y)) (by positivity)
    · exact Good4.smul (good4_check (by decide) verify42) (t := (z)) (by positivity)

end RD.TC.R2

end
