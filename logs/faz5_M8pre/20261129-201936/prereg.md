# Ön kayıt — faz5_M8pre, ikinci kayıt koşusu (ilk kayıt 20261129-194657 BAŞARISIZ)

Yazan: experimenter. Zaman: `prereg_sha256.txt`'deki `date` damgası. Bu klasör, ilk kayıt koşusu başarısız olduktan
sonra ve ikinci kayıt koşusundan ÖNCE açıldı.

**İlk kaydın sonucu (değiştirilmeden saklanır):** results/faz5_M8pre/20261129-194657 — `lake build Goldbach.Final`
(733 s) ve `lake build Goldbach.Analytic.M7eAxioms` (103 s) exit 0; kök `lake build` exit 1: aynı lake çağrısında
paralel derlenen 26 `*Axioms` modülü (her biri Mathlib'in tamamını içe aktarıyor) `failed to read file
'…/Mathlib/….olean(.private)'` hatası verdi (14.5 GB RAM; kaynak hatası değil, Lean hatası da değil).
Ölçütler (a), (d), (e), (f), (i) false; all_success_criteria = false. Durum: başarısız.

**Bu kayıt:** kapsam (D, F, H), ön adım çıktıları, geçerlilik ölçütleri (a)–(i), süreç kuralları ve ölçüt
uygulaması, ilk klasördeki `prereg.md` (sha256 f8bc457440af685f090ad9bc869ea81e9b990d23a750b0f0ff12052227ec3cdb) ve
`prereg_addendum.md` ADDENDUM 1 ile BİREBİR aynıdır. Ön adım dosyaları (decl_dump_before.txt,
decl_signatures_before.txt, pre_*.txt, orig_copy_sha256.txt, big_files.txt) ilk klasörden değiştirilmeden kopyalanır;
özgün kaynak kopyası aynı (results_big/faz5_M8pre/20261129-194657/orig, `--orig`). Lean kaynaklarında ilk kayıttan
bu yana değişiklik YOK (ölçüt (h) kayıt başı ağaç listesi ilk kaydın env.txt listesiyle karşılaştırılır; sonuç
metrics'e bilgi olarak girer).

**Tek fark (yalnız derleme yöntemi):** faz5_M8pre_build.sh adım 1: `Goldbach.Final` ve kökün içe aktardığı 32
`*Axioms` modülünün HER BİRİ ayrı lake çağrısıyla sıralı derlenir, sonra kök hedef. Betik değişikliği ilk kayıttan
sonra, bu kayıttan önce yapıldı (sha'sı env.txt'de).
