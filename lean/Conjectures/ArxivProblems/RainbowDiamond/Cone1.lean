import Conjectures.ArxivProblems.RainbowDiamond.Averaging
import Conjectures.ArxivProblems.RainbowDiamond.BlockGram
import Conjectures.ArxivProblems.RainbowDiamond.Setup
import Conjectures.ArxivProblems.RainbowDiamond.Symmetrization

/-
Barycentric certificate for block region 1.
Mark 0 denotes a nonneighbor, 1 a closed neighbor outside T, 2 an edge of
T outside X and 3 an edge of X. The penalties vanish on the graph.
The matrices and the linear multipliers are explicit and each monomial
coefficient of the symmetrized bound is checked in the kernel.
-/

/- RdTTable1 -/

section

namespace RD.TC.R1
def b13 : ℕ := 124577872981266
def b15 : ℕ := 2927843856369844
def b19 : ℕ := 107507065057447
def b20 (p : ℕ) : ℕ := (0x28e982e732ac8000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def b21 (p : ℕ) : ℕ := (0xf23ed8c25f430000000000000000024500f44eaa420003347df838357 >>> (60 * p)) % 1152921504606846976
def b22 (p : ℕ) : ℕ := (0x63055aa604ae2000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def b24 (p : ℕ) : ℕ := (0x9c353191f3c4a000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def b25 (p : ℕ) : ℕ := (0x3f3aeb761cc790030c674229c032000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def b30 (p : ℕ) : ℕ := (0x14f92513c452b00171a72efcbf110008cd38a904d180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a89d86697d900000000000000000000000000000000000000000000000000000000000000000000000000000076198d9bba2f000a89ca9dd128e000b73ae26d5933001221d3a1f4f39000000000000000000029cf16d664f0000000000000000000000000000000000000000000000000000000000000004dc836de7c9c00000000000000000000000000000000000000000000000000000000000000000000000000000073f3f12bd8cc000ab090029b7200003ba2e8853ebb0000000000000000000000000000000000000000000000000000000000000003d30fdd639b2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b8fe1965bbe7004e65e274755260000000000000000000000000000000000000000000000004b26f933b685000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def b31 (p : ℕ) : ℕ := (0x346829df769920040d2849c2173800269e974051cae0000000000000000000000000000000005c601ba5ef6d0001ba22ede7a4c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011af93fe19583002fd7f77e2b19900182ecfd21c3a4005f87b54b3d5fc000000000000000000d35611c923c500011a8982d13eb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000425fd4f8b2d3001529d8ad794e1002e9b4ddc3865c0000000000000000002343cd3b8f1b0000000000000000009b9ed799ce1100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ecee009b9ee1300d13394601d9ee0000000000000000000000000000000000000000000000027b9833257bf6000000000000000000e22e9b9226a4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def b32 (p : ℕ) : ℕ := (0x4d31f9eba0d7a004be35f0b377e2001e89bcf498e2b003a8aa4c158402000000000000000000be0755b29a570007f15307caea9000000000000000000000000000000000000000000000000ea64582f3f28000000000000000000000000000000000000000000000000000000000000000000000000000002b5c0d1a3ed0c0034f6859c1d13c001df7b46da700e004f065a965092a00000000000000000082185de942f60000000000000000000000000000000000000000000000000000000000000005c739566e1900000000000000000000000000000000000000000000000000000000000000000000000000000021c477bd27f900028bd09f449ded0020251bcbaec2200330c0328e84fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b6def9848f1de0095272685f9b5e000000000000000000000000000000000000000000000000d86a598ba548000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def h11 : ℕ := 30139361982410
def h14 : ℕ := 242223174230496
def h15 : ℕ := 251510762249112
def h22 (p : ℕ) : ℕ := (0x14d1e78ff04b000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def i10 : ℕ := 75457650470108
def i11 : ℕ := 83407674771775
def i14 : ℕ := 723539026971898
def i15 : ℕ := 2344137725202316
def i19 : ℕ := 233571554209105
def i21 (p : ℕ) : ℕ := (0x9abb04d48863000000000000000 >>> (60 * p)) % 1152921504606846976
def i22 (p : ℕ) : ℕ := (0x389b73f9a924e000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def i25 (p : ℕ) : ℕ := (0x23934b4e38388000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def i30 (p : ℕ) : ℕ := (0x4f03468baed90000000000000000000000000000000000000000000000006a0f83ac69d30001755ef1bf2d30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ef1dc9b95ba0000000000000000008502518ea1120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f2059aff976000000000000000000283d81ecdb9900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029a2999c01420000000000000000008ba1d80a7992000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def i31 (p : ℕ) : ℕ := (0x5332ccf2371c000f9f307820dd600072d0ef1052210000000000000000000000000000000004dcebd646dab000c3b696ec5afc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab8f3fa69dc7000000000000000000ab0127c2849b0000000000000000005f0eb423f192000705e30bebfcc000f61d155cdc7a0000000000000000000000000000000000000000000000008998d40adbb00000000000000000000000000000000000000000000000000000000000000000000000000000003fd7978ee03400003c872b59cee0013826913254610000000000000000004d49e1fea2910002026f6432aa4000a4c15c83472b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c526be97d9ce001fdbf6d8642f8000000000000000000000000000000000000000000000001f3aa5e730d7e0001948e89e193b002d93a62bf0215000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def i32 (p : ℕ) : ℕ := (0x121efad5e0567000000000000000000000000000000000000000000000000c53a41149b2a0018619dae124550000000000000000000000000000000000000000000000009eca69ad2bf30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000d52125d40000000000000000001992c10076360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012255a5fc42b9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aac88e4b862d0000000000000000018fb594ea9fc9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def m10 : ℕ := 181715321908
def m11 : ℕ := 1046315172737
def m12 : ℕ := 1108973130219
def m13 : ℕ := 679641580577
def m14 : ℕ := 3877590744429
def m15 : ℕ := 3506751574741
def m20 (p : ℕ) : ℕ := (0x1128f526b00000008c109fcf60000000000000000000007224ec78e >>> (60 * p)) % 1152921504606846976
def m21 (p : ℕ) : ℕ := (0x1e93dba19d0000014759be2da000000000000000000001df58e3ab7 >>> (60 * p)) % 1152921504606846976
def m22 (p : ℕ) : ℕ := (0x31bda3e736000002c9fa2c935000000000000000000000f15f84d65 >>> (60 * p)) % 1152921504606846976
def p10 : ℕ := 1965743355754200
def p11 : ℕ := 10715740922013291
def p12 : ℕ := 13347100542881160
def p13 : ℕ := 14872243203203494
def p14 : ℕ := 40797704683379089
def p15 : ℕ := 25948544694670785
def p16 : ℕ := 6122245636985628
def p17 : ℕ := 26230260854096649
def p18 : ℕ := 35285038886428275
def p19 : ℕ := 15205091522426775
def p20 (p : ℕ) : ℕ := (0x36a99571f6be60000000000000000006b6f27573586001c2a62612e810 >>> (60 * p)) % 1152921504606846976
def p21 (p : ℕ) : ℕ := (0x9363af8685d5700735d89b40dc3a000d63bccee645c0085a5a3afdf1c1 >>> (60 * p)) % 1152921504606846976
def p22 (p : ℕ) : ℕ := (0xd90ddecd3818e001004d6980f9c20036d4ce4606d0a006998390df0f2b >>> (60 * p)) % 1152921504606846976
def p23 (p : ℕ) : ℕ := (0x604331b06fe97004a0167b7f129f001d0033308eba3005ee6f9ad76d98 >>> (60 * p)) % 1152921504606846976
def p24 (p : ℕ) : ℕ := (0x833cf766be46c0096e767f602dfb00580020b40fec000b7e2e89921771 >>> (60 * p)) % 1152921504606846976
def p25 (p : ℕ) : ℕ := (0x790a1823de4dc00264a478040dd800392494dfde2cb005984148dde49d >>> (60 * p)) % 1152921504606846976
def p30 (p : ℕ) : ℕ := (0xc6dc1de7a0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002304d7dfe2ea00053f1c399a03d0000000000000000000000000000000000000000000000000000000000000003e768b27ddeb000000000000000000000000000000000000000000000000399afea834a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f3edf1ea920003775b465687b00000000000000000000000000000000000000000000000053e94f68a7dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000256788f52d6e >>> (60 * p)) % 1152921504606846976
def p31 (p : ℕ) : ℕ := (0x7880219eef0900000000000000000000000000000000000000000000000081db739797db0015da82197bf63000000000000000000000000000000000000000000000000e949eaaa30c500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026aaeeeb68ec000cbdf2abe1aec00000000000000000000000000000000000000000000000123bd88b9fade0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e894ce74922 >>> (60 * p)) % 1152921504606846976
def p32 (p : ℕ) : ℕ := (0x17870f72e2f200000000000000000000000000000000000000000000000010c6a2a64b14000f578f0b6e68800000000000000000000000000000000000000000000000081625ba21349000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000388012f67c45000e484d33f891e000000000000000000000000000000000000000000000000fdde18e4be1d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051d9589baf20 >>> (60 * p)) % 1152921504606846976
def q20 (p : ℕ) : ℕ := (0x23c8d22515b1000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def q30 (p : ℕ) : ℕ := (0xe6ad6bb298bc00108ae990f94bb00067d6f68f6d7100519c6c685a48c0000000000000000000a8015b7fd070005e7b804c6a0f0043ae0f076eca40000000000000000000000000000000003703ef9a3797000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053ab8e7af7400000000000000000000000000000000012195072684a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def q31 (p : ℕ) : ℕ := (0x279cef644bdb80038d1ed8fb020c00162f49e29547d00b51801a58371e0000000000000000020fec6179204d00053b0960c228d00dac101e64bff000000000000000000000000000000000099214232d44100088d252885c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000711b8416b6c2000000000000000000b880c654cf3a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976
def q32 (p : ℕ) : ℕ := (0x35c486d5d412e004f79d18fae7e5002743edb8ce45e009f02e279d75f2000000000000000002b0fb599ccbb5002f5a484c850890092dc71d982a35000000000000000000000000000000001804c632cd8d30017169fe8a8afd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000551ccd1d04ee0000000000000000005b1d8d0fd382000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (60 * p)) % 1152921504606846976

end RD.TC.R1

end

/- RdTNat1 -/

section

namespace RD.TC.R1

def pos20 (a : ℕ) : ℕ :=
  12 * q20 a + 129900 * m20 a + p10

def neg20 (a : ℕ) : ℕ :=
  12 * p20 a + 10 * b20 a + i10 * emptyPair a

def pos21 (a : ℕ) : ℕ :=
  12 * q20 a + 129900 * m21 a + 238020 * m20 a + p11

def neg21 (a : ℕ) : ℕ :=
  12 * p21 a + 10 * b21 a + 12 * p20 a + 10 * b20 a + i11 * emptyPair a

def pos22 (a : ℕ) : ℕ :=
  15 * q20 a + 129900 * m22 a + 259800 * m20 a + p12

def neg22 (a : ℕ) : ℕ :=
  12 * p22 a + 10 * b22 a + 15 * p20 a + 10 * b20 a + 900 * h22 a

def pos23 (a : ℕ) : ℕ :=
  2 * i21 a + 238020 * m21 a + 108120 * m20 a + p13 + b13 * bd a

def neg23 (a : ℕ) : ℕ :=
  12 * p23 a + 12 * p21 a + 10 * b21 a

def pos24 (a : ℕ) : ℕ :=
  2 * i22 a + 238020 * m22 a + 259800 * m21 a + 238020 * m20 a + p14

def neg24 (a : ℕ) : ℕ :=
  12 * p24 a + 10 * b24 a + 12 * p22 a + 10 * b22 a + 15 * p21 a + 10 * b21 a + 1620 * h22 a + i14 * emptyPair a

def pos25 (a : ℕ) : ℕ :=
  259800 * m22 a + 129900 * m20 a + p15 + b15 * bd a

def neg25 (a : ℕ) : ℕ :=
  12 * p25 a + 10 * b25 a + 15 * p22 a + 10 * b22 a + 1800 * h22 a + i15 * emptyPair a

def pos26 (a : ℕ) : ℕ :=
  108120 * m21 a + p16

def neg26 (a : ℕ) : ℕ :=
  12 * p23 a

def pos27 (a : ℕ) : ℕ :=
  108120 * m22 a + 238020 * m21 a + p17

def neg27 (a : ℕ) : ℕ :=
  12 * p24 a + 10 * b24 a + 15 * p23 a + 720 * h22 a

def pos28 (a : ℕ) : ℕ :=
  2 * i25 a + 238020 * m22 a + 129900 * m21 a + p18

def neg28 (a : ℕ) : ℕ :=
  12 * p25 a + 10 * b25 a + 15 * p24 a + 10 * b24 a + 1620 * h22 a

def pos29 (a : ℕ) : ℕ :=
  129900 * m22 a + p19 + b19 * bd a

def neg29 (a : ℕ) : ℕ :=
  15 * p25 a + 10 * b25 a + 900 * h22 a + i19 * emptyPair a

def pos30 (a b c : ℕ) : ℕ :=
  12 * q30 (c3 a b c) + p20 a + b20 a * bd b + ZG.tm 1 1 0 0 a b + bad3 a b c

def neg30 (a b c : ℕ) : ℕ :=
  12 * p30 (c3 a b c) + 10 * b30 (c3 a b c) + q20 a + 500 * m10 * mx c + ZG.tp 1 1 0 0 a b

def pos31 (a b c : ℕ) : ℕ :=
  12 * q31 (c3 a b c) + 12 * q30 (c3 a b c) + 2 * i30 (c3 a b c) + p21 a + b21 a * bd b + 8 * h11 * tt c + ZG.tm 1 1 0 1 a b + bad3 a b c

def neg31 (a b c : ℕ) : ℕ :=
  12 * p31 (c3 a b c) + 10 * b31 (c3 a b c) + 12 * p30 (c3 a b c) + 10 * b30 (c3 a b c) + i21 a * emptyPair b + 500 * m11 * mx c + ZG.tp 1 1 0 1 a b

def pos32 (a b c : ℕ) : ℕ :=
  12 * q32 (c3 a b c) + 15 * q30 (c3 a b c) + p22 a + b22 a * bd b + ZG.tm 1 1 0 2 a b + bad3 a b c

def neg32 (a b c : ℕ) : ℕ :=
  12 * p32 (c3 a b c) + 10 * b32 (c3 a b c) + 15 * p30 (c3 a b c) + 10 * b30 (c3 a b c) + i22 a * emptyPair b + 500 * m12 * mx c + ZG.tp 1 1 0 2 a b

def pos33 (a b c : ℕ) : ℕ :=
  12 * q31 (c3 a b c) + 2 * i31 (c3 a b c) + p23 a + ZG.tm 1 1 0 3 a b + bad3 a b c

def neg33 (a b c : ℕ) : ℕ :=
  12 * p31 (c3 a b c) + 10 * b31 (c3 a b c) + 500 * m13 * mx c + ZG.tp 1 1 0 3 a b

def pos34 (a b c : ℕ) : ℕ :=
  12 * q32 (c3 a b c) + 2 * i32 (c3 a b c) + 15 * q31 (c3 a b c) + p24 a + b24 a * bd b + 8 * h14 * tt c + ZG.tm 1 1 0 4 a b + bad3 a b c

def neg34 (a b c : ℕ) : ℕ :=
  12 * p32 (c3 a b c) + 10 * b32 (c3 a b c) + 15 * p31 (c3 a b c) + 10 * b31 (c3 a b c) + 500 * m14 * mx c + ZG.tp 1 1 0 4 a b

def pos35 (a b c : ℕ) : ℕ :=
  15 * q32 (c3 a b c) + p25 a + b25 a * bd b + 8 * h15 * tt c + ZG.tm 1 1 0 5 a b + bad3 a b c

def neg35 (a b c : ℕ) : ℕ :=
  15 * p32 (c3 a b c) + 10 * b32 (c3 a b c) + i25 a * emptyPair b + 500 * m15 * mx c + ZG.tp 1 1 0 5 a b

def pos40 (a b c d e f : ℕ) : ℕ :=
  p30 (c3 a b c) + b30 (c3 a b c) * bd d + ZG.tm 1 2 a 0 (ext b c) (ext d e) + 10443057878520387 * bad4 a b c d e f

def neg40 (a b c d e f : ℕ) : ℕ :=
  q30 (c3 a b c) + i30 (c3 a b c) * emptyPair d + 500 * m20 a * mx f + ZG.tp 1 2 a 0 (ext b c) (ext d e)

def pos41 (a b c d e f : ℕ) : ℕ :=
  p31 (c3 a b c) + b31 (c3 a b c) * bd d + ZG.tm 1 2 a 1 (ext b c) (ext d e) + 10443057878520387 * bad4 a b c d e f

def neg41 (a b c d e f : ℕ) : ℕ :=
  q31 (c3 a b c) + i31 (c3 a b c) * emptyPair d + 500 * m21 a * mx f + ZG.tp 1 2 a 1 (ext b c) (ext d e)

def pos42 (a b c d e f : ℕ) : ℕ :=
  p32 (c3 a b c) + b32 (c3 a b c) * bd d + 8 * h22 a * tt f + ZG.tm 1 2 a 2 (ext b c) (ext d e) + 10443057878520387 * bad4 a b c d e f

def neg42 (a b c d e f : ℕ) : ℕ :=
  q32 (c3 a b c) + i32 (c3 a b c) * emptyPair d + 500 * m22 a * mx f + ZG.tp 1 2 a 2 (ext b c) (ext d e)

end RD.TC.R1

end

/- RdTPoly1 -/

section

namespace RD.TC.R1
noncomputable section

def coefN (x y z : ℝ) : ℕ → ℕ → ℝ
  | 1, _ => (x * x * x) * ((p10 : ℝ) - (0 : ℝ)) + (x * x * y) * ((p11 : ℝ) - (0 : ℝ)) + (x * x * z) * ((p12 : ℝ) - (0 : ℝ)) + (x * y * y) * ((p13 : ℝ) - (0 : ℝ)) + (x * y * z) * ((p14 : ℝ) - (0 : ℝ)) + (x * z * z) * ((p15 : ℝ) - (0 : ℝ)) + (y * y * y) * ((p16 : ℝ) - (0 : ℝ)) + (y * y * z) * ((p17 : ℝ) - (0 : ℝ)) + (y * z * z) * ((p18 : ℝ) - (0 : ℝ)) + (z * z * z) * ((p19 : ℝ) - (0 : ℝ))
  | 2, p => (x * x) * ((p20 p : ℝ) - (q20 p : ℝ)) + (x * y) * ((p21 p : ℝ) - (0 : ℝ)) + (x * z) * ((p22 p : ℝ) - (0 : ℝ)) + (y * y) * ((p23 p : ℝ) - (0 : ℝ)) + (y * z) * ((p24 p : ℝ) - (0 : ℝ)) + (z * z) * ((p25 p : ℝ) - (0 : ℝ))
  | 3, p => (x) * ((p30 p : ℝ) - (q30 p : ℝ)) + (y) * ((p31 p : ℝ) - (q31 p : ℝ)) + (z) * ((p32 p : ℝ) - (q32 p : ℝ))
  | _, _ => 0

def coefB (x y z : ℝ) : ℕ → ℕ → ℝ
  | 1, _ => (x * y * y) * (b13 : ℝ) + (x * z * z) * (b15 : ℝ) + (z * z * z) * (b19 : ℝ)
  | 2, p => (x * x) * (b20 p : ℝ) + (x * y) * (b21 p : ℝ) + (x * z) * (b22 p : ℝ) + (y * z) * (b24 p : ℝ) + (z * z) * (b25 p : ℝ)
  | 3, p => (x) * (b30 p : ℝ) + (y) * (b31 p : ℝ) + (z) * (b32 p : ℝ)
  | _, _ => 0

def coefI (x y z : ℝ) : ℕ → ℕ → ℝ
  | 1, _ => (x * x * x) * (i10 : ℝ) + (x * x * y) * (i11 : ℝ) + (x * y * z) * (i14 : ℝ) + (x * z * z) * (i15 : ℝ) + (z * z * z) * (i19 : ℝ)
  | 2, p => (x * y) * (i21 p : ℝ) + (x * z) * (i22 p : ℝ) + (z * z) * (i25 p : ℝ)
  | 3, p => (x) * (i30 p : ℝ) + (y) * (i31 p : ℝ) + (z) * (i32 p : ℝ)
  | _, _ => 0

def coefH (x y z : ℝ) : ℕ → ℕ → ℝ
  | 1, _ => (x * y) * (h11 : ℝ) + (y * z) * (h14 : ℝ) + (z * z) * (h15 : ℝ)
  | 2, p => (z) * (h22 p : ℝ)
  | _, _ => 0

def coefC (x y z : ℝ) : ℕ → ℕ → ℝ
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
  Z1 a b := (x * x) * ((ZG.tp 1 1 0 0 a b : ℝ) - ZG.tm 1 1 0 0 a b) +
    (x * y) * ((ZG.tp 1 1 0 1 a b : ℝ) - ZG.tm 1 1 0 1 a b) +
    (x * z) * ((ZG.tp 1 1 0 2 a b : ℝ) - ZG.tm 1 1 0 2 a b) +
    (y * y) * ((ZG.tp 1 1 0 3 a b : ℝ) - ZG.tm 1 1 0 3 a b) +
    (y * z) * ((ZG.tp 1 1 0 4 a b : ℝ) - ZG.tm 1 1 0 4 a b) +
    (z * z) * ((ZG.tp 1 1 0 5 a b : ℝ) - ZG.tm 1 1 0 5 a b)
  Z2 p a b := (x) * ((ZG.tp 1 2 p 0 a b : ℝ) - ZG.tm 1 2 p 0 a b) +
    (y) * ((ZG.tp 1 2 p 1 a b : ℝ) - ZG.tm 1 2 p 1 a b) +
    (z) * ((ZG.tp 1 2 p 2 a b : ℝ) - ZG.tm 1 2 p 2 a b)
  P3 := 1 * ((x * x) + (x * y) + (x * z) + (y * y) + (y * z) + (z * z))
  P4 := 10443057878520387 * ((x) + (y) + (z))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem eq1 (x y z : ℝ) :
    hr1 (wt x y z) (10 * x + 8 * y + 10 * z) (12 * x + 12 * y + 15 * z) (2 * y) =
    15900046798800 * (x * x * x * x) + 15900042639784 * (x * x * x * y) + 1613893396259580 * (x * x * x * z) + 15900042131270 * (x * x * y * y) + 15900032561487 * (x * x * y * z) + 15900038435240 * (x * x * z * z) + 15900045844656 * (x * y * y * y) + 15900038496350 * (x * y * y * z) + 15900035977597 * (x * y * z * z) + 347518781302315 * (x * z * z * z) + 15900048157704 * (y * y * y * y) + 15900046699692 * (y * y * y * z) + 15900045586605 * (y * y * z * z) + 583146762470395 * (y * z * z * z) + 15900047679005 * (z * z * z * z) := by
  simp only [hr1, wt, hbase, hbase2, coefN, coefB, coefI, coefH, coefC, coefM, b13, b15, b19, h11, h14, h15, i10, i11, i14, i15, i19, m10, m11, m12, m13, m14, m15, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem eq2 (x y z : ℝ) :
    hr2 (wt x y z) (10 * x + 8 * y + 10 * z) (12 * x + 12 * y + 15 * z) (2 * y) =
    (x * x * x) • sub2 pos20 neg20 + (x * x * y) • sub2 pos21 neg21 + (x * x * z) • sub2 pos22 neg22 + (x * y * y) • sub2 pos23 neg23 + (x * y * z) • sub2 pos24 neg24 + (x * z * z) • sub2 pos25 neg25 + (y * y * y) • sub2 pos26 neg26 + (y * y * z) • sub2 pos27 neg27 + (y * z * z) • sub2 pos28 neg28 + (z * z * z) • sub2 pos29 neg29 := by
  funext a
  simp only [hr2, wt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub2, pos20, neg20, pos21, neg21, pos22, neg22, pos23, neg23, pos24, neg24, pos25, neg25, pos26, neg26, pos27, neg27, pos28, neg28, pos29, neg29, hbase, hbase2, one, coefN, coefB, coefI, coefH, coefC, coefM, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem eq3 (x y z : ℝ) :
    hr3 (wt x y z) (10 * x + 8 * y + 10 * z) (12 * x + 12 * y + 15 * z) (2 * y) =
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
end RD.TC.R1

end

/- RdTChecks1 -/

section

namespace RD.TC.R1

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

end RD.TC.R1

end

/- RdTValid1 -/

section

namespace RD.TC.R1

set_option maxHeartbeats 4000000 in
theorem valid (d n : ℕ) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : (d:ℝ) = (10 * x + 8 * y + 10 * z)) (hn : (n:ℝ) = (12 * x + 12 * y + 15 * z)) (hu : (1:ℝ) = (2 * y))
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
    · exact Gram.smul (A := fun a b => (ZG.tp 1 1 0 0 a b : ℝ) - ZG.tm 1 1 0 0 a b)
        (ZG.tgram1 1 0) (t := (x * x)) (by positivity)
    · exact Gram.smul (A := fun a b => (ZG.tp 1 1 0 1 a b : ℝ) - ZG.tm 1 1 0 1 a b)
        (ZG.tgram1 1 1) (t := (x * y)) (by positivity)
    · exact Gram.smul (A := fun a b => (ZG.tp 1 1 0 2 a b : ℝ) - ZG.tm 1 1 0 2 a b)
        (ZG.tgram1 1 2) (t := (x * z)) (by positivity)
    · exact Gram.smul (A := fun a b => (ZG.tp 1 1 0 3 a b : ℝ) - ZG.tm 1 1 0 3 a b)
        (ZG.tgram1 1 3) (t := (y * y)) (by positivity)
    · exact Gram.smul (A := fun a b => (ZG.tp 1 1 0 4 a b : ℝ) - ZG.tm 1 1 0 4 a b)
        (ZG.tgram1 1 4) (t := (y * z)) (by positivity)
    · exact Gram.smul (A := fun a b => (ZG.tp 1 1 0 5 a b : ℝ) - ZG.tm 1 1 0 5 a b)
        (ZG.tgram1 1 5) (t := (z * z)) (by positivity)
  · intro p
    simp only [wt]
    apply Gram.add
    apply Gram.add
    · exact Gram.smul (A := fun a b => (ZG.tp 1 2 p 0 a b : ℝ) - ZG.tm 1 2 p 0 a b)
        (ZG.tgram2 1 p 0) (t := (x)) (by positivity)
    · exact Gram.smul (A := fun a b => (ZG.tp 1 2 p 1 a b : ℝ) - ZG.tm 1 2 p 1 a b)
        (ZG.tgram2 1 p 1) (t := (y)) (by positivity)
    · exact Gram.smul (A := fun a b => (ZG.tp 1 2 p 2 a b : ℝ) - ZG.tm 1 2 p 2 a b)
        (ZG.tgram2 1 p 2) (t := (z)) (by positivity)
  · rw [hom1, hs, hn, hu, eq1]
    have hpos : 0 < y := by linarith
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

end RD.TC.R1

end
