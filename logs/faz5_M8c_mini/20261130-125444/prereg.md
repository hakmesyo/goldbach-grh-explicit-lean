# Ön kayıt — faz5_M8c_mini (Statement.lean ve StatementBridge.lean doc-string düzeltmesi; critic 20261130-0930 T4)

Taslak saati (`date`): 2026-11-30 12:54:13 (taslak 12:44 civarı başladı; bu saat son doldurma). Kayıttan (record) önce yazıldı; sha256'sı kayıt başlamadan `prereg_sha256.txt`'ye yazılır,
kayıt betiği bunu doğrular (ölçüt a). Deterministik; seed=0 yalnız kaydedilir.
Dayanak: orchestrator görev metni (2026-11-30, M8c-mini); reviews/20261130-0930-critic.md T4 (a–e), K1, K5.

## Değişiklik (kayıttan önce yapıldı; kayıt sırasında kaynak yazılmaz)
- Yalnız iki yeni modülün yorum ve doc-string'leri değişti: `code/lean/Goldbach/Statement.lean` (M8c sha ef96b933…6fa5 →
  caba0916420de82ee67f18004059e73b9a0c528ef90e4d7401c83c34ae6f7e1c) ve `code/lean/Goldbach/StatementBridge.lean`
  (60cd42fe…2784 → a4b62fd857ff77e7d33b33405eadb855c5a9f1bd84dd6a0d73689659a4eb7952). Tanımlar, ifadeler ve
  kanıtlar değişmedi. Eski 128 modül, BoxSharpParams.lean, kök Goldbach.lean, Hypotheses.lean değişmedi.
- (a) LaTeX etiketleri yerine makale numaraları: thm:main → Theorem 1.1, cor:all → Corollary 1.2, hyp:D1/hyp:D2 →
  Theorem 2.1/2.2 (paper/sections/s1_intro.tex:14,20 ve s2_inputs.tex:53,63; ortam sayacı `lemma`, bölüm başına; derlenmiş
  <data>/paper_staging/20261129-v7 .aux: thm:main 1.1, cor:all 1.2, hyp:D1 2.1, hyp:D2 2.2). Makale bu
  girdileri "Theorem 2.1/2.2" diye numaralar; "hypothesis (D1)/(D2)" adı makalede yok, bu yüzden kullanılmadı.
  (b) D1_BMOR: "Restricted to primitive characters; hence implied by [BMOR, Thm 1.1]."
  (c) BinaryGoldbachUpTo: OeSHP uyarısı (çift denetim yalnız 4·10^17'ye kadar), Hypotheses.lean:223-227 ile aynı içerik.
  (d) GRH: "This is equivalent to GRH for primitive characters (imprimitive ones add only zeros on `Re s = 0`)."
  (e) ∑ᶠ: modül başlığına finsum geleneği; zeroCountL/zeroCountZeta doc-string'lerine sonluluğun kanıtlandığı yer:
  `Goldbach.Analytic.bmorZeroSet_finite` (χ ilkel) ve `Goldbach.Analytic.bwZeroSet_finite`, modül
  `Goldbach.Analytic.ZeroSets` (code/lean/Goldbach/Analytic/ZeroSets.lean:72, 86).
- Değişiklikten önce iki dosyanın kopyası <data>/cache/m8c_mini/old_m8c/ altına alındı (sha'ları M8c
  sources_sha256_end.txt ile aynı; kayıtta ölçüt f bunu yeniden denetler).

## Geliştirme sırasında yapılanlar (beyan; kayıt ölçütüne sayılmaz)
- Hiçbir `lake build` yapılmadı: .lake/build kayıt başında M8c kayıt sonundakiyle aynı olmalı (ölçüt b ve bilgi alanları),
  yeniden derleme kayıtta olur.
- Parmak izi aracının (code/scripts/m8c_mini_fp_snippet.lean) ilk sürümü `Expr` toString kullanıyordu; eski kopyada >4 dk
  çıktı vermedi (paylaşılan alt terimlerin ağaç olarak basılması), süreç durduruldu. Sürüm 2 DAG'ı numaralı düğüm tablosu
  olarak basar; eski kopyada 26 sabit, 75 s (dev, <data>/cache/m8c_mini/dev2; results'a girmedi).
- Negatif test betiğini düzenlerken bir `sed -i` komutu denendi; izin sistemi reddetti, komut çalışmadı (yedek dosya
  oluşmadı, denetlendi); düzenleme Edit aracıyla yapıldı. Lean kaynaklarına etkisi yok.
- Duman testi 1: results/faz5_M8c_mini_smoke/20261130-124319 (`--smoke`: dört lake build atlandı, .olean'lar M8c'deki).
  e, m tasarım gereği false; h de false çıktı: "22 / 5"→"21 / 5" kopyasında Statement.mainTheorem ve corollary'nin yanında
  `Statement.mainTheorem._proof_1` (21 sayısal sabitinin `Nat.AtLeastTwo` yardımcı ispatı) de farklıydı; ilk taslaktaki
  izinli küme {mainTheorem, corollary} buna dar geldi. Düzeltme (yalnız h'nin kapsamı): izinli farklar
  `Statement.mainTheorem`, `Statement.corollary` ve bunların `._proof_N` yardımcı sabitleri. Aynı duman testinde M8c
  .olean'ından (fp_mod) alınan parmak izi eski ve yeni metinle aynıydı (26 sabit).
- Duman testi 2: results/faz5_M8c_mini_smoke/20261130-124923, düzeltilmiş h ile: yalnız e ve m false (tasarım gereği).
- Metrik negatif testi (sentetik): ilk deneme results/faz5_M8c_mini_negtest/20261130-125354 başarısız, betik hiç
  çalışmadı (komut satırında `cd` hatası; klasörde FAILED.txt). Resmî: results/faz5_M8c_mini_negtest/20261130-125407 →
  18/18 (P + her ölçüt için bir vaka + h için ek kapsam vakası h2). Hedef ölçüt her vakada false ve
  all_success_criteria false. İki vakada hedefle birlikte başka bir ölçüt de false çıkıyor (critic K1 gereği açıkça):
  g vakasında h de false (bozulan fp_new, h'nin karşılaştırmasında da kullanılıyor), l vakasında o da false (BoxSharpParams
  dosyası o'nun izinli kümesinde değil). Diğer 15 vakada yalnız hedef ölçüt false.

## Kayıt komutu
`bash code/scripts/faz5_M8c_mini_run.sh --run results/faz5_M8c_mini/<STAMP> --seed 0` (çalışma dizini proje kökü). Adımlar
sıralı, her biri ayrı süreç, eşzamanlı başka Lean süreci yok; ham çıktılar <data>/results_big/
faz5_M8c_mini/<STAMP>/out/ (.lean dışındaki 2 MB altı dosyalar koşu klasörüne kopyalanır; hepsi big_files.txt'de):
1. build_Statement, build_StatementBridge, build_BoxSharpParams: `lake build <Modül>`; build_root: `lake build Goldbach`.
2. elab_Statement, elab_StatementBridge: `lake env lean Goldbach/<Dosya>.lean`.
3. mkfp: `m8c_mini_util.py mkfp` → fp_old.lean (eski kopya + parmak izi komutu), fp_new.lean (yeni metin + komut),
   fp_mod.lean (`import Goldbach.Statement` + komut; yeni .olean'dan), fp_neg.lean (yeni metinde "22 / 5"→"21 / 5").
   fp_old, fp_new, fp_mod, fp_neg: `lake env lean <dosya>`.
4. checks: `lake env lean ../scripts/m8c_checks.lean` (M8c'deki betik, değişmedi: TYPECONST, aksiyomlar, kapanışlar).
5. lc_Statement, lc_StatementBridge: `lake env <toolchain>/bin/leanchecker.exe -v <Modül>`; rs_root:
   `lake env lean --run ../scripts/m8b_root_replay.lean Goldbach`.
6. Bitiş: kaynak ağacı ve .lake/build yeniden hash; 128 eski .olean M8b listesiyle (m8c_buildhash.sh); metrikler.
Tek koşu sınırı RUN_LIMIT_S = 6900 s. Kayıt sırasında kaynak dosyası yazılmaz; `python -c`, heredoc, `sed -i`, /tmp yok.

## Başarı ölçütleri (metrics.json → criteria; anahtarlar bu listeyle birebir ve aynı sırada)
- **a_prereg_sha**: prereg.md'nin sha256'sı prereg_sha256.txt'deki değerle aynı (kayıt başında).
- **b_old_olean_start**: kayıt başında 128 eski Goldbach .olean'ının sha256'sı M8b build_sha256_end.txt (liste sha 869df27a…)
  ile aynı, sayı tam 128.
- **c_sources_vs_m8c**: M8c sources_sha256_end.txt'deki `paper/` dışı her yol kayıt başındaki listede; farklı olanlar ⊆
  {Statement.lean, StatementBridge.lean} ve Statement.lean farklı. (`paper/sections/s11_lean.tex` writer ajanı paralel
  çalıştığı için yalnız bilgi.)
- **d_forbidden_tokens**: iki düzenlenen dosyada, yorumlar (iç içe blok, doc, satır yorumları) çıkarılınca
  `sorry|admit|native_decide|axiom|skipKernelTC|debug.` 0 (critic K5: son iki desen eklendi).
- **e_builds**: build_Statement, build_StatementBridge, build_BoxSharpParams, build_root, elab_Statement, elab_StatementBridge:
  hepsi exit 0, hata satırı 0, "declaration uses 'sorry'" 0.
- **f_comment_only_source_diff**: iki dosyanın her biri için eski kopyanın sha'sı M8c listesindekiyle aynı ve yorumlar
  çıkarılmış token dizisi eski = yeni (Lean sözcükleyici: `--`, iç içe `/- -/`, `/-- -/`, `/-! -/`; dizgeler tek token);
  Statement.lean'in ham metni farklı.
- **g_fingerprint_equal**: fp_old, fp_new, fp_mod exit 0, hata 0; `Statement` kökenli her sabit için (ad, tür, evren
  parametreleri, tipin ve değerin tam ifade DAG'ı) üç çıktı birebir aynı, sayı > 0 ve M8CMINI_FP_COUNT ile eşit,
  Statement.mainTheorem ve Statement.corollary dahil; bu ikisinin tip ve değerlerinin pretty-print'i (M8CMINI_PP) üçünde aynı.
- **h_fingerprint_negctrl**: fp_neg'de değiştirme sayısı ≥ 1, exit 0, hata 0; fp_new'den farklı sabitler boş değil,
  Statement.mainTheorem'i içerir ve her biri `Statement.mainTheorem`, `Statement.corollary` ya da bunların `._proof_N`
  yardımcı sabiti (düzenli ifade `^Statement\.(mainTheorem|corollary)(\._proof_\d+)?$`).
- **i_bridge_typeconst_axioms**: checks exit 0, hata 0; `StatementBridge.mainTheorem_holds` ve `corollary_holds` için TYPECONST
  ok=true; collectAxioms ve `#print axioms` ⊆ {propext, Classical.choice, Quot.sound}.
- **j_statement_closure**: Statement modülünün statement ve full kapanışlarında Goldbach adı 0 ve başka Goldbach modülünden
  sabit 0; negatif kontrol (final_theoremA statement kapanışı) Goldbach adı > 0; Statement.lean import satırları tam olarak
  ["import Mathlib"], modül verisi importları ⊆ {Init, Mathlib}.
- **k_leanchecker**: lc_Statement ve lc_StatementBridge exit 0, stderr boş, stdout tam olarak ["replaying <Modül>"]; rs_root
  exit 0, stderr boş, "M8B_ROOT_OK Goldbach".
- **l_boxsharp_unchanged**: .lake/build'de BoxSharpParams'ın bütün dosyaları (olean, ilean, trace, ir …) kayıt sonunda M8c
  build_sha256_end.txt ile aynı sha.
- **m_new_oleans_rebuilt**: kayıtta "Built Goldbach.Statement" (build_Statement), "Built Goldbach.StatementBridge"
  (build_StatementBridge), "Built Goldbach" (build_root) görüldü ve Statement.olean ile StatementBridge.olean'ın kayıt sonu
  sha'sı M8c'dekinden farklı.
- **n_old_olean_end**: kayıt sonunda 128 eski .olean M8b listesiyle aynı (128/128).
- **o_build_diff_scope**: kayıt sonu .lake/build listesi ile M8c build_sha256_end.txt arasında değişen/eklenen/silinen her
  dosya yalnız Statement.*, StatementBridge.* (lib/lean ve ir) ya da kök Goldbach.* dosyası.
- **p_sources_start_eq_end**: kaynak ağacı (`paper/` dışı: Goldbach .lean, lakefile, manifest, toolchain, M8b/M8c/M8c-mini
  betikleri, code/m8c_toy) kayıt başı = sonu.
all_success_criteria = a…p'nin hepsi. Bilgi (ölçüt değil): süreler, built satırları, yeni .olean sha'ları, s11_lean.tex farkı,
parmak izi sha'ları, mainTheorem/corollary pretty-print metni.

## Kapsam dışı
Eski 128 modülün yeniden derlenmesi ya da leanchecker'ı, BoxSharpParams leanchecker'ı (dosyaları değişmedi: ölçüt l),
Hypotheses.lean doc-string düzeltmesi (son temiz tur), `--fresh`, dış denetleyiciler, köprü negatif testi (N1/N2; M8c'de
yapıldı, ifade değişmediği için g ve h yerine geçer), oyuncak leanchecker kontrolü, provenance.

## Başarısızlık
Bir ölçüt false çıkarsa sonuç olduğu gibi raporlanır; kaynak kayıttan sonra düzeltilirse yeni zaman damgalı kayıt açılır, bu
klasör silinmez.
