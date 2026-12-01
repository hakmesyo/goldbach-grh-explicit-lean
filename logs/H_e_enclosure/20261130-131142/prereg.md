# Ön kayıt: H_e_enclosure (claims #146 → tam analiz)

Yazıldığı an: tam koşudan önce (klasör 20261130-131142). Kod: code/numerics/H_e_enclosure.py,
sha256 223a25a54f62586e61285fa3b3f42d404fcfb3a1668a62e36602ae865fb893e8 (env.txt'deki hash bununla aynı olmalı).

**Nicelik:** H(e) = 2 + 2/e − e (Lemma K, code/notes/lemmas_4c_part4.md §3 adım 4).

**Yöntem:** üç bağımsız titiz kapsama — (A) python-flint arb, 256 bit; (B) mpmath.iv, 60 basamak;
(C) tam rasyonel: e ∈ [S_40, S_40 + 1/(40!·40)], H e'de azalan olduğundan H ∈ [H(üst), H(alt)].
Deterministik; seed 0 yalnız kaydedilir.

**Ölçütler (önceden):**
1. c1: her üç kapsamanın alt ucu > 0.
2. c2: 4 anlamlı basamak sabit — her kapsamanın alt ve üst ucu 4 anlamlı basamağa (half-even) aynı değere yuvarlanır
   ve üç kapsama bu değerde uyuşur.
3. Üç kapsamanın kesişimi boş değil (tutarlılık).
Hepsi true ise #146 için "tam analiz" satırı açılır; değilse koşu "başarısız" yazılır.

**Ek (ölçüt değil):** makaledeki "≈ 0.0175" yazımı için kesişimin [0.01745, 0.01755) içinde olduğu kontrol edilir;
Lean teoremi `two_add_two_div_e_sub_e_pos` yalnız okunur (satır, dosya sha256, const44 `#print axioms` satırı), derlenmez.

**Duman testleri:** results/H_e_enclosure_smoke/20261130-131114 (başarısız: mpmath uç dönüşümü 53 bite yuvarlıyordu; FAILED.txt),
results/H_e_enclosure_smoke/20261130-131138 (düzeltme sonrası, tüm ölçütler true; düşük hassasiyet, claims için kullanılmaz).
