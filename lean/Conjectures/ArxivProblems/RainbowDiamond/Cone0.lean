import Conjectures.ArxivProblems.RainbowDiamond.Averaging
import Conjectures.ArxivProblems.RainbowDiamond.BlockGram
import Conjectures.ArxivProblems.RainbowDiamond.Setup
import Conjectures.ArxivProblems.RainbowDiamond.Symmetrization

/-
Barycentric certificate for block region 0.
Mark 0 denotes a nonneighbor, 1 a closed neighbor outside T, 2 an edge of
T outside X and 3 an edge of X. The penalties vanish on the graph.
The matrices and the linear multipliers are explicit and each monomial
coefficient of the symmetrized bound is checked in the kernel.
-/

/- RdTTable0 -/

section

namespace RD.TC.R0
def b13 : ℕ := 275060962224105
def b14 : ℕ := 245961499870804
def b16 : ℕ := 650934956685666
def b21 (p : ℕ) : ℕ := (0x6504c295d4656000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def b30 (p : ℕ) : ℕ := (0x3519de2a973001637399c859060002a04468885a20000000000000000000000000000000000000000000000002ba8ed926a60000000000000000000000000000000000000000000000000111afedad997000000000000000000000000000000000000000000000000000000000000000000000000000001b8d0b75cd61f001a6e37e3cca35002cdb6eedb55710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003885c9c672ae00000000000000000000000000000000000000000000000000000000000000000000000000000832deecbce858008611058c9df6f000000000000000000000000000000000000000000000000541d0157a940000000000000000000000000000000000000000000000000000000000000000000000000000001930ed8666a5d000000000000000000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def b31 (p : ℕ) : ℕ := (0x1c902c2d16f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d273e27de85001c72640419a44000a01515185590000012f2bdbce1f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008163b52c0f700000000000000000000000000000000000000000000000000000000000000000000000000000172198a58721a00197a1b9802030002f9507a6c4d01000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006461a091c56a60067c64ba742fe400000000000000000000000000000000000000000000000064ef9b35fe4d000f688a3aebd4300000000000000000000000000000000000000000000000000000000000000076fb115a981d000000000000000000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def b32 (p : ℕ) : ℕ := (0x77a2261e46ab0000d5b275544cb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a21108d770d80021e03216b4261001a12eef17decb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d2f9d9add46b00154e0f07e42d50032335988837d7000062d12917d6f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db1970f1952980116446810c64d5000000000000000000000000000000000000000000000002e8f4f99d70f8000000000000000000000000000000000000000000000000000000000000000000000000000000f2e3cfb72238000000000000000000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def c12 : ℕ := 2935936345801
def c13 : ℕ := 1498267226189
def c14 : ℕ := 4846466089555
def c20 (p : ℕ) : ℕ := (0x783cfa8ff00000c773d5ec6900000000000000000001acd09af525 >>> (60 * p)) % 1152921504606846976
def c21 (p : ℕ) : ℕ := (0xc6d796e81f000005da4bffa00000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def c22 (p : ℕ) : ℕ := (0x8eff33163800000d8a8c29c8b00000f63855102e00000914521e83b >>> (60 * p)) % 1152921504606846976
def i11 : ℕ := 2030262028451529
def i14 : ℕ := 84677879828720
def i17 : ℕ := 12268040701957
def i21 (p : ℕ) : ℕ := (0x1c4102090daed0036e9482f8a49d00184bd2142ba22000000000000000 >>> (60 * p)) % 1152921504606846976
def i22 (p : ℕ) : ℕ := (0x21eccc0d8f74f000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def i23 (p : ℕ) : ℕ := (0x2e639f48bcef6000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def i24 (p : ℕ) : ℕ := (0x58363cf721110044b22296283c4000c8f55be2c86400180390a65ddac >>> (60 * p)) % 1152921504606846976
def i25 (p : ℕ) : ℕ := (0x8fa52bca45ec000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def i30 (p : ℕ) : ℕ := (0x26c645ff01c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002454a74a5e7c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fdb2e54bf2660000000000000000038a6f98a8e060000000000000000000e03905aa6336000cb4535266a3d002a1710755445c000000000000000000000000000000000620e9e2196870000000000000000000000000000000000000000000000000000000000000000000000000000002fc65af4b75a000149481f985f80000000000000000000000000000000000000000000000000455678725db00007ee381914b9000000000000000000000000000000000000000000000000000000000000000891add2e1b700000000000000000000000000000000000000000000000000000000000000007bbdd69fb7c9002b74c2d303f9d00011073c936417000000000000000000000000000000001dd2536edf06e003202070f9248700194812c48e099000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def i31 (p : ℕ) : ℕ := (0xbc8f3b4441c80013f3fb85972330011813b4d8f9fd000000000000000000000000000000000b3632371951c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b198114c373000000000000000000000000000000000000000000000000952e8bb8901d000859dd54c0bf7000d82dde82a34b000000000000000000000000000000000000000000000000495a6599bb02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bfb0bd44127d00000000000000000054657df036f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013c84323fb305000000000000000000000000000000000000000000000000d1db1648070e000d2038be1916d000dfc0c4fbdad8000000000000000000000000000000000771ce63c95430007ae1dc5c698f000000000000000000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def i32 (p : ℕ) : ℕ := (0x12f5217c187c80025928cdb1854600130ecdb628e2a000000000000000000000000000000001216a8f9a36f1000103bb44ad0d7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b681764faa1900225b093fc305f000000000000000002648d5c8fa04700000000000000000180255b9e27b10018138cea59a1f001e3ea7e32cc4a000000000000000000000000000000000000000000000001ccbc8711f49e000000000000000000000000000000000000000000000000000000000000000f43b5f2d507c001c97818de02870000000000000000005bdb597f28ea000000000000000001851a7a938933000b83a6e7edd7e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021d1dbfce29cf000fde3f703acba000000000000000000000000000000001e091558052f60018c3e9a692ddb00256209482e2a60000000000000000000000000000000000000000000000009014b6475fb5000000000000000000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def m10 : ℕ := 67206462980
def m11 : ℕ := 1481278873187
def m12 : ℕ := 424653287921
def m13 : ℕ := 1361655507636
def m14 : ℕ := 1665350118354
def m15 : ℕ := 269251163783
def m20 (p : ℕ) : ℕ := (0x1d9ff2a57e000000479ec573c000005a005c61e8 >>> (60 * p)) % 1152921504606846976
def m21 (p : ℕ) : ℕ := (0x792e9a61c000000990295ffc0000000000000000000003098d0f89 >>> (60 * p)) % 1152921504606846976
def m22 (p : ℕ) : ℕ := (0x21959cc893000002850a26787000000000000000000007ccc242c17 >>> (60 * p)) % 1152921504606846976
def p10 : ℕ := 870558346110220
def p11 : ℕ := 19940712847987564
def p13 : ℕ := 28687971919985800
def p14 : ℕ := 16658950056180100
def p16 : ℕ := 9937854365154300
def p17 : ℕ := 12158938165123652
def p18 : ℕ := 3800077207000776
def p19 : ℕ := 2423908312331224
def p20 (p : ℕ) : ℕ := (0x1324fea8b5a6f000062267186d24 >>> (60 * p)) % 1152921504606846976
def p21 (p : ℕ) : ℕ := (0x249938863a30006b3a4615389be002e63bd133b8a0 >>> (60 * p)) % 1152921504606846976
def p22 (p : ℕ) : ℕ := (0x985acb69d942c >>> (60 * p)) % 1152921504606846976
def p23 (p : ℕ) : ℕ := (0x929b3762c76600322898d82a3ef00371a29e60e266 >>> (60 * p)) % 1152921504606846976
def p24 (p : ℕ) : ℕ := (0xf63c7f0c11d42 >>> (60 * p)) % 1152921504606846976
def p25 (p : ℕ) : ℕ := (0xb6acac0b7510c >>> (60 * p)) % 1152921504606846976
def p30 (p : ℕ) : ℕ := (0x2bb98d5a13610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003de03937e45f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d0a4f399d >>> (60 * p)) % 1152921504606846976
def p31 (p : ℕ) : ℕ := (0x532f105fe5970000000000000000000000000000000000000000000000000000000000000005c4af3b8047800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067356b690b8a00117e6215b9c9900000000000000000000000000000000000000000000000097022ae7ee800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004978036b86af >>> (60 * p)) % 1152921504606846976
def p32 (p : ℕ) : ℕ := (0xd82f09368c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033c5e2466de000000000000000000000000000000000000000000000001efcd70cd40f10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c25c3ebffbb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f30805e3ddce >>> (60 * p)) % 1152921504606846976
def q12 : ℕ := 2063772858849436
def q15 : ℕ := 1590696865144280
def q20 (p : ℕ) : ℕ := (0x222f8d9d07e0023fbc0235c040000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def q21 (p : ℕ) : ℕ := (0x6d4c4f901cd5c000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def q22 (p : ℕ) : ℕ := (0xd4328d0a4ada007981748cd230a00af34396871360000000000000000 >>> (60 * p)) % 1152921504606846976
def q23 (p : ℕ) : ℕ := (0x43c66520c4830000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def q24 (p : ℕ) : ℕ := (0x7fc79fb2169140048dce07b26ab700a37086fe78368000000000000000 >>> (60 * p)) % 1152921504606846976
def q25 (p : ℕ) : ℕ := (0x1059be3d74e960034713b363213200a3a530fe0818c000000000000000 >>> (60 * p)) % 1152921504606846976
def q30 (p : ℕ) : ℕ := (0x961db1684cb00055c4e6d14cf2001acf2d6158a530084505989ab77a000000000000000001ec349a6213c900225c7718ce649008f1f91fdba90900000000000000000000000000000000299d59b0930120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003faf92c19b9d000af97c74b3575000d2df1c8ba35c000000000000000000000000000000000138762b3cb4b00040e1e1fc1aa40000000000000000000000000000000000000000000000003e757e2327d700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019e432521d6300000000000000000000000000000000000000000000000000000000000000173332c53a1c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def q31 (p : ℕ) : ℕ := (0xe8a24b31397f0020b451027ef8e0026edc765f83a1006929c9362131c000000000000000002b96a5a3daeee0035778bdc8752d006e4a9eb0562bb0000000000000000000000000000000027cd55750b2cb000c63166b6a5a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036a59961494c00043eec2face7200077efaa6c78000000000000000000000000000000000000000000000000001ac726e72e10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def q32 (p : ℕ) : ℕ := (0x65988352cf44000d2d063cb12f80026c11a27bbea000adeee2b18c60000000000000000000220f38dc107e400505bc229962ef00cf4cdab1d23a600000000000000000000000000000000487aacdc58ab60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a51091a2d580011979a7d8e28a0018d4ec8464f88000000000000000000000000000000001fdd0f343b8cf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc5514aafe8b000c0d247eb7b16000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976

end RD.TC.R0

end

/- RdTNat0 -/

section

namespace RD.TC.R0

def pos20 (a : ℕ) : ℕ :=
  10 * q20 a + 129900 * m20 a + p10

def neg20 (a : ℕ) : ℕ :=
  10 * p20 a + 27700 * c20 a

def pos21 (a : ℕ) : ℕ :=
  10 * q21 a + 12 * q20 a + 129900 * m21 a + 259800 * m20 a + p11

def neg21 (a : ℕ) : ℕ :=
  10 * p21 a + 10 * b21 a + 12 * p20 a + 27700 * c21 a + 61800 * c20 a + i11 * emptyPair a

def pos22 (a : ℕ) : ℕ :=
  10 * q22 a + 12 * q20 a + 129900 * m22 a + 238020 * m20 a

def neg22 (a : ℕ) : ℕ :=
  10 * p22 a + 12 * p20 a + 27700 * c22 a + 62660 * c20 a + q12

def pos23 (a : ℕ) : ℕ :=
  10 * q23 a + 12 * q21 a + 259800 * m21 a + 129900 * m20 a + p13 + b13 * bd a

def neg23 (a : ℕ) : ℕ :=
  10 * p23 a + 12 * p21 a + 10 * b21 a + 61800 * c21 a + 34100 * c20 a

def pos24 (a : ℕ) : ℕ :=
  10 * q24 a + 12 * q22 a + 12 * q21 a + 2 * i21 a + 259800 * m22 a + 238020 * m21 a + 238020 * m20 a + p14 + b14 * bd a

def neg24 (a : ℕ) : ℕ :=
  10 * p24 a + 12 * p22 a + 12 * p21 a + 10 * b21 a + 61800 * c22 a + 62660 * c21 a + 69060 * c20 a + i14 * emptyPair a

def pos25 (a : ℕ) : ℕ :=
  10 * q25 a + 12 * q22 a + 2 * i22 a + 238020 * m22 a + 108120 * m20 a

def neg25 (a : ℕ) : ℕ :=
  10 * p25 a + 12 * p22 a + 62660 * c22 a + 34960 * c20 a + q15

def pos26 (a : ℕ) : ℕ :=
  12 * q23 a + 129900 * m21 a + p16 + b16 * bd a

def neg26 (a : ℕ) : ℕ :=
  12 * p23 a + 34100 * c21 a

def pos27 (a : ℕ) : ℕ :=
  12 * q24 a + 12 * q23 a + 2 * i23 a + 129900 * m22 a + 238020 * m21 a + p17

def neg27 (a : ℕ) : ℕ :=
  12 * p24 a + 12 * p23 a + 34100 * c22 a + 69060 * c21 a + i17 * emptyPair a

def pos28 (a : ℕ) : ℕ :=
  12 * q25 a + 12 * q24 a + 2 * i24 a + 238020 * m22 a + 108120 * m21 a + p18

def neg28 (a : ℕ) : ℕ :=
  12 * p25 a + 12 * p24 a + 69060 * c22 a + 34960 * c21 a

def pos29 (a : ℕ) : ℕ :=
  12 * q25 a + 2 * i25 a + 108120 * m22 a + p19

def neg29 (a : ℕ) : ℕ :=
  12 * p25 a + 34960 * c22 a

def pos30 (a b c : ℕ) : ℕ :=
  10 * q30 (c3 a b c) + p20 a + ZG.tm 0 1 0 0 a b + 2512724268872343 * bad3 a b c

def neg30 (a b c : ℕ) : ℕ :=
  10 * p30 (c3 a b c) + 10 * b30 (c3 a b c) + q20 a + 500 * m10 * mx c + ZG.tp 0 1 0 0 a b

def pos31 (a b c : ℕ) : ℕ :=
  10 * q31 (c3 a b c) + 12 * q30 (c3 a b c) + p21 a + b21 a * bd b + ZG.tm 0 1 0 1 a b + 2512724268872343 * bad3 a b c

def neg31 (a b c : ℕ) : ℕ :=
  10 * p31 (c3 a b c) + 10 * b31 (c3 a b c) + 12 * p30 (c3 a b c) + 10 * b30 (c3 a b c) + q21 a + i21 a * emptyPair b + 500 * m11 * mx c + ZG.tp 0 1 0 1 a b

def pos32 (a b c : ℕ) : ℕ :=
  10 * q32 (c3 a b c) + 12 * q30 (c3 a b c) + 2 * i30 (c3 a b c) + p22 a + 320 * c12 * bd c + ZG.tm 0 1 0 2 a b + 2512724268872343 * bad3 a b c

def neg32 (a b c : ℕ) : ℕ :=
  10 * p32 (c3 a b c) + 10 * b32 (c3 a b c) + 12 * p30 (c3 a b c) + 10 * b30 (c3 a b c) + q22 a + i22 a * emptyPair b + 500 * m12 * mx c + ZG.tp 0 1 0 2 a b

def pos33 (a b c : ℕ) : ℕ :=
  12 * q31 (c3 a b c) + p23 a + 320 * c13 * bd c + ZG.tm 0 1 0 3 a b + 2512724268872343 * bad3 a b c

def neg33 (a b c : ℕ) : ℕ :=
  12 * p31 (c3 a b c) + 10 * b31 (c3 a b c) + q23 a + i23 a * emptyPair b + 500 * m13 * mx c + ZG.tp 0 1 0 3 a b

def pos34 (a b c : ℕ) : ℕ :=
  12 * q32 (c3 a b c) + 12 * q31 (c3 a b c) + 2 * i31 (c3 a b c) + p24 a + 320 * c14 * bd c + ZG.tm 0 1 0 4 a b + 2512724268872343 * bad3 a b c

def neg34 (a b c : ℕ) : ℕ :=
  12 * p32 (c3 a b c) + 10 * b32 (c3 a b c) + 12 * p31 (c3 a b c) + 10 * b31 (c3 a b c) + q24 a + i24 a * emptyPair b + 500 * m14 * mx c + ZG.tp 0 1 0 4 a b

def pos35 (a b c : ℕ) : ℕ :=
  12 * q32 (c3 a b c) + 2 * i32 (c3 a b c) + p25 a + ZG.tm 0 1 0 5 a b + 2512724268872343 * bad3 a b c

def neg35 (a b c : ℕ) : ℕ :=
  12 * p32 (c3 a b c) + 10 * b32 (c3 a b c) + q25 a + i25 a * emptyPair b + 500 * m15 * mx c + ZG.tp 0 1 0 5 a b

def pos40 (a b c d e f : ℕ) : ℕ :=
  p30 (c3 a b c) + b30 (c3 a b c) * bd d + 320 * c20 a * bd f + ZG.tm 0 2 a 0 (ext b c) (ext d e) + 9993571341191135 * bad4 a b c d e f

def neg40 (a b c d e f : ℕ) : ℕ :=
  q30 (c3 a b c) + i30 (c3 a b c) * emptyPair d + 500 * m20 a * mx f + ZG.tp 0 2 a 0 (ext b c) (ext d e)

def pos41 (a b c d e f : ℕ) : ℕ :=
  p31 (c3 a b c) + b31 (c3 a b c) * bd d + 320 * c21 a * bd f + ZG.tm 0 2 a 1 (ext b c) (ext d e) + 9993571341191135 * bad4 a b c d e f

def neg41 (a b c d e f : ℕ) : ℕ :=
  q31 (c3 a b c) + i31 (c3 a b c) * emptyPair d + 500 * m21 a * mx f + ZG.tp 0 2 a 1 (ext b c) (ext d e)

def pos42 (a b c d e f : ℕ) : ℕ :=
  p32 (c3 a b c) + b32 (c3 a b c) * bd d + 320 * c22 a * bd f + ZG.tm 0 2 a 2 (ext b c) (ext d e) + 9993571341191135 * bad4 a b c d e f

def neg42 (a b c d e f : ℕ) : ℕ :=
  q32 (c3 a b c) + i32 (c3 a b c) * emptyPair d + 500 * m22 a * mx f + ZG.tp 0 2 a 2 (ext b c) (ext d e)

end RD.TC.R0

end

/- RdTPoly0 -/

section

namespace RD.TC.R0
noncomputable section

def coefN (x y z : ℝ) : ℕ → ℕ → ℝ
  | 1, _ => (x * x * x) * ((p10 : ℝ) - (0 : ℝ)) + (x * x * y) * ((p11 : ℝ) - (0 : ℝ)) + (x * x * z) * ((0 : ℝ) - (q12 : ℝ)) + (x * y * y) * ((p13 : ℝ) - (0 : ℝ)) + (x * y * z) * ((p14 : ℝ) - (0 : ℝ)) + (x * z * z) * ((0 : ℝ) - (q15 : ℝ)) + (y * y * y) * ((p16 : ℝ) - (0 : ℝ)) + (y * y * z) * ((p17 : ℝ) - (0 : ℝ)) + (y * z * z) * ((p18 : ℝ) - (0 : ℝ)) + (z * z * z) * ((p19 : ℝ) - (0 : ℝ))
  | 2, p => (x * x) * ((p20 p : ℝ) - (q20 p : ℝ)) + (x * y) * ((p21 p : ℝ) - (q21 p : ℝ)) + (x * z) * ((p22 p : ℝ) - (q22 p : ℝ)) + (y * y) * ((p23 p : ℝ) - (q23 p : ℝ)) + (y * z) * ((p24 p : ℝ) - (q24 p : ℝ)) + (z * z) * ((p25 p : ℝ) - (q25 p : ℝ))
  | 3, p => (x) * ((p30 p : ℝ) - (q30 p : ℝ)) + (y) * ((p31 p : ℝ) - (q31 p : ℝ)) + (z) * ((p32 p : ℝ) - (q32 p : ℝ))
  | _, _ => 0

def coefB (x y z : ℝ) : ℕ → ℕ → ℝ
  | 1, _ => (x * y * y) * (b13 : ℝ) + (x * y * z) * (b14 : ℝ) + (y * y * y) * (b16 : ℝ)
  | 2, p => (x * y) * (b21 p : ℝ)
  | 3, p => (x) * (b30 p : ℝ) + (y) * (b31 p : ℝ) + (z) * (b32 p : ℝ)
  | _, _ => 0

def coefI (x y z : ℝ) : ℕ → ℕ → ℝ
  | 1, _ => (x * x * y) * (i11 : ℝ) + (x * y * z) * (i14 : ℝ) + (y * y * z) * (i17 : ℝ)
  | 2, p => (x * y) * (i21 p : ℝ) + (x * z) * (i22 p : ℝ) + (y * y) * (i23 p : ℝ) + (y * z) * (i24 p : ℝ) + (z * z) * (i25 p : ℝ)
  | 3, p => (x) * (i30 p : ℝ) + (y) * (i31 p : ℝ) + (z) * (i32 p : ℝ)
  | _, _ => 0

def coefH (x y z : ℝ) : ℕ → ℕ → ℝ
  | _, _ => 0

def coefC (x y z : ℝ) : ℕ → ℕ → ℝ
  | 1, _ => (x * z) * (c12 : ℝ) + (y * y) * (c13 : ℝ) + (y * z) * (c14 : ℝ)
  | 2, p => (x) * (c20 p : ℝ) + (y) * (c21 p : ℝ) + (z) * (c22 p : ℝ)
  | _, _ => 0

def coefM (x y z : ℝ) : ℕ → ℕ → ℝ
  | 1, _ => (x * x) * (m10 : ℝ) + (x * y) * (m11 : ℝ) + (x * z) * (m12 : ℝ) + (y * y) * (m13 : ℝ) + (y * z) * (m14 : ℝ) + (z * z) * (m15 : ℝ)
  | 2, p => (x) * (m20 p : ℝ) + (y) * (m21 p : ℝ) + (z) * (m22 p : ℝ)
  | _, _ => 0

def wt (x y z : ℝ) : Weights where
  N := coefN x y z
  B := coefB x y z
  I := coefI x y z
  H := coefH x y z
  C := coefC x y z
  M := coefM x y z
  Z1 a b := (x * x) * ((ZG.tp 0 1 0 0 a b : ℝ) - ZG.tm 0 1 0 0 a b) +
    (x * y) * ((ZG.tp 0 1 0 1 a b : ℝ) - ZG.tm 0 1 0 1 a b) +
    (x * z) * ((ZG.tp 0 1 0 2 a b : ℝ) - ZG.tm 0 1 0 2 a b) +
    (y * y) * ((ZG.tp 0 1 0 3 a b : ℝ) - ZG.tm 0 1 0 3 a b) +
    (y * z) * ((ZG.tp 0 1 0 4 a b : ℝ) - ZG.tm 0 1 0 4 a b) +
    (z * z) * ((ZG.tp 0 1 0 5 a b : ℝ) - ZG.tm 0 1 0 5 a b)
  Z2 p a b := (x) * ((ZG.tp 0 2 p 0 a b : ℝ) - ZG.tm 0 2 p 0 a b) +
    (y) * ((ZG.tp 0 2 p 1 a b : ℝ) - ZG.tm 0 2 p 1 a b) +
    (z) * ((ZG.tp 0 2 p 2 a b : ℝ) - ZG.tm 0 2 p 2 a b)
  P3 := 2512724268872343 * ((x * x) + (x * y) + (x * z) + (y * y) + (y * z) + (z * z))
  P4 := 9993571341191135 * ((x) + (y) + (z))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem eq1 (x y z : ℝ) :
    hr1 (wt x y z) (10 * x + 10 * y + 8 * z) (10 * x + 12 * y + 12 * z) (2 * z) =
    24536079999800 * (x * x * x * x) + 24536075997020 * (x * x * x * y) + 24536075921520 * (x * x * x * z) + 24536073615882 * (x * x * y * y) + 24536066090922 * (x * x * y * z) + 24536073511092 * (x * x * z * z) + 689146051873590 * (x * y * y * y) + 24536067305310 * (x * y * y * z) + 24536067355780 * (x * y * z * z) + 2209620102864340 * (x * z * z * z) + 24536080163240 * (y * y * y * y) + 24536077075396 * (y * y * y * z) + 24536075310138 * (y * y * z * z) + 24536077237340 * (y * z * z * z) + 24536080243272 * (z * z * z * z) := by
  simp only [hr1, wt, hbase, hbase2, coefN, coefB, coefI, coefH, coefC, coefM, b13, b14, b16, c12, c13, c14, i11, i14, i17, m10, m11, m12, m13, m14, m15, p10, p11, p13, p14, p16, p17, p18, p19, q12, q15, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem eq2 (x y z : ℝ) :
    hr2 (wt x y z) (10 * x + 10 * y + 8 * z) (10 * x + 12 * y + 12 * z) (2 * z) =
    (x * x * x) • sub2 pos20 neg20 + (x * x * y) • sub2 pos21 neg21 + (x * x * z) • sub2 pos22 neg22 + (x * y * y) • sub2 pos23 neg23 + (x * y * z) • sub2 pos24 neg24 + (x * z * z) • sub2 pos25 neg25 + (y * y * y) • sub2 pos26 neg26 + (y * y * z) • sub2 pos27 neg27 + (y * z * z) • sub2 pos28 neg28 + (z * z * z) • sub2 pos29 neg29 := by
  funext a
  simp only [hr2, wt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub2, pos20, neg20, pos21, neg21, pos22, neg22, pos23, neg23, pos24, neg24, pos25, neg25, pos26, neg26, pos27, neg27, pos28, neg28, pos29, neg29, hbase, hbase2, one, coefN, coefB, coefI, coefH, coefC, coefM, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem eq3 (x y z : ℝ) :
    hr3 (wt x y z) (10 * x + 10 * y + 8 * z) (10 * x + 12 * y + 12 * z) (2 * z) =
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
end RD.TC.R0

end

/- RdTChecks0 -/

section

namespace RD.TC.R0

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

end RD.TC.R0

end

/- RdTValid0 -/

section

namespace RD.TC.R0

set_option maxHeartbeats 4000000 in
theorem valid (d n : ℕ) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : (d:ℝ) = (10 * x + 10 * y + 8 * z)) (hn : (n:ℝ) = (10 * x + 12 * y + 12 * z)) (hu : (1:ℝ) = (2 * z))
    (hc : 5*n ≤ 6*(d+1)) :
    Valid (wt x y z) d n := by
  constructor
  · intro k p
    rcases k with _|(_|(_|(_|k))) <;> simp only [wt, coefB] <;> first | positivity | exact le_rfl
  · intro k p
    rcases k with _|(_|(_|(_|k))) <;> simp only [wt, coefI] <;> first | positivity | exact le_rfl
  · intro k p; exact le_rfl
  · intro k p
    rcases k with _|(_|(_|(_|k))) <;> simp only [wt, coefC] <;> first | positivity | exact le_rfl
  · intro k p
    rcases k with _|(_|(_|(_|k))) <;> simp only [wt, coefM] <;> first | positivity | exact le_rfl
  · exact .inl hc
  · simp only [wt]
    apply Gram.add
    apply Gram.add
    apply Gram.add
    apply Gram.add
    apply Gram.add
    · exact Gram.smul (A := fun a b => (ZG.tp 0 1 0 0 a b : ℝ) - ZG.tm 0 1 0 0 a b)
        (ZG.tgram1 0 0) (t := (x * x)) (by positivity)
    · exact Gram.smul (A := fun a b => (ZG.tp 0 1 0 1 a b : ℝ) - ZG.tm 0 1 0 1 a b)
        (ZG.tgram1 0 1) (t := (x * y)) (by positivity)
    · exact Gram.smul (A := fun a b => (ZG.tp 0 1 0 2 a b : ℝ) - ZG.tm 0 1 0 2 a b)
        (ZG.tgram1 0 2) (t := (x * z)) (by positivity)
    · exact Gram.smul (A := fun a b => (ZG.tp 0 1 0 3 a b : ℝ) - ZG.tm 0 1 0 3 a b)
        (ZG.tgram1 0 3) (t := (y * y)) (by positivity)
    · exact Gram.smul (A := fun a b => (ZG.tp 0 1 0 4 a b : ℝ) - ZG.tm 0 1 0 4 a b)
        (ZG.tgram1 0 4) (t := (y * z)) (by positivity)
    · exact Gram.smul (A := fun a b => (ZG.tp 0 1 0 5 a b : ℝ) - ZG.tm 0 1 0 5 a b)
        (ZG.tgram1 0 5) (t := (z * z)) (by positivity)
  · intro p
    simp only [wt]
    apply Gram.add
    apply Gram.add
    · exact Gram.smul (A := fun a b => (ZG.tp 0 2 p 0 a b : ℝ) - ZG.tm 0 2 p 0 a b)
        (ZG.tgram2 0 p 0) (t := (x)) (by positivity)
    · exact Gram.smul (A := fun a b => (ZG.tp 0 2 p 1 a b : ℝ) - ZG.tm 0 2 p 1 a b)
        (ZG.tgram2 0 p 1) (t := (y)) (by positivity)
    · exact Gram.smul (A := fun a b => (ZG.tp 0 2 p 2 a b : ℝ) - ZG.tm 0 2 p 2 a b)
        (ZG.tgram2 0 p 2) (t := (z)) (by positivity)
  · rw [hom1, hs, hn, hu, eq1]
    have hpos : 0 < z := by linarith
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

end RD.TC.R0

end
