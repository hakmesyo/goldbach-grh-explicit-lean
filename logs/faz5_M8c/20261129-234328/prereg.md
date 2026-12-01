# Ön kayıt — faz5_M8c (Statement.lean + köprü, bağımlılık kapanışı, Box↔Sharp, leanchecker negatif kontrolü, Mathlib provenance)

Taslak saati (`date`): 2026-11-29 23:34:25. Kayıttan (record) önce yazıldı; sha256'sı kayıt başlamadan `prereg_sha256.txt`'ye
yazılır ve kayıt betiği bunu doğrular (ölçüt a). Deterministik; seed=0 yalnız kaydedilir.
Dayanak: görev metni (orchestrator, 2026-11-29), reviews/20261129-2335-critic.md "M8c için öncelikli öneriler" 1–6, 8;
reviews/20261129-2200-reviewer-lean.md C3.

## Mimari (zorunlu kural)
- Mevcut 128 bildirimli modülün hiçbiri değiştirilmedi. Yeni modüller: `Goldbach.Statement` (yalnız `import Mathlib`),
  `Goldbach.StatementBridge` (Statement + Final), `Goldbach.BoxSharpParams` (Cert.BoxLemmaU + Cert.SharpDefs). Eski
  modüllerin hiçbiri bunları import etmez. Kök `Goldbach.lean`'e yalnız 3 import satırı eklendi (sonuna); ilk 128 satırın
  sha256'sı M8b kaynak listesindeki kök sha'sıyla aynı (680049584f17…45f5).
- M8c başlangıç anlık görüntüsü (her M8c derlemesinden ve kaynak değişikliğinden ÖNCE): results/faz5_M8c_predev/20261129-231950
  → 128 eski .olean M8b ile aynı; .lake/build'in 1032 dosyalık listesinin sha256'sı = 869df27a…c39a (M8b build_sha256_end.txt ile
  bayt bayt aynı).

## Geliştirme sırasında yapılanlar (beyan; kayıt ölçütüne sayılmaz)
- Yeni üç modül `lake env lean` ile denendi, sonra `lake build Goldbach.Statement`, `…StatementBridge`, `…BoxSharpParams` ile
  derlendi (yalnız bu üç modül "Built"; eski modüller "Replayed", yeniden derlenmedi). Kök henüz yeniden derlenmedi (kayıtta
  derlenecek).
- code/scripts/m8c_checks.lean bir kez geliştirme verisi üzerinde koşturuldu (sonuçlar scratchpad'de; results'a girmedi). Bu
  koşuda final_theoremA kapanışı ve aşağıdaki vekil adların durumu GÖRÜLDÜ; vekil listesi (ölçüt m) bundan sonra yazıldı.
  `Goldbach.D1_BMOR._proof_1…7` (D1_BMOR tanımının yardımcı ispat sabitleri; aynı alt terimleri olan D1_used'un
  derlenmesinde yeniden kullanılır) kapanışta görüldü; `Goldbach.D1_BMOR`'un kendisi görülmedi. Ölçüt m tam ad eşitliğiyle sınar.
- Oyuncak projede (code/m8c_toy → <data>/cache/m8c_toy/dev1, dev2) leanchecker negatif kontrolü denendi:
  Bad'de leanchecker exit 1 + "(kernel) declaration type mismatch"; kök betiği exit 1; Good exit 0.
- Metrik betiğinin negatif testi sentetik girdiyle denendi (deneme klasörleri <data>/cache/m8c_negtest/try-*);
  ilk denemede sentetik üreteçte bir hata (checks.out'un üzerine yazılması) bulundu ve düzeltildi; ikinci deneme 21/21. Resmî
  negatif test kayıttan önce results/faz5_M8c_negtest/<zaman>/ altında yeniden koşulur ve sonucu ADDENDUM'a yazılır.

## Kayıt komutu
`bash code/scripts/faz5_M8c_run.sh --run results/faz5_M8c/<STAMP> --seed 0` (çalışma dizini proje kökü). Adımlar sıralı, her
biri ayrı süreç, eşzamanlı başka Lean süreci yok; ham çıktılar <data>/results_big/faz5_M8c/<STAMP>/out/
(2 MB altı olanlar koşu klasörüne de kopyalanır; big_files.txt'de yol, boyut, sha256):
1. build_Statement, build_StatementBridge, build_BoxSharpParams: `lake build <Modül>`; build_root: `lake build Goldbach`.
2. elab_*: `lake env lean Goldbach/<Dosya>.lean` (tam elaborasyon, .olean yazmaz).
3. checks: `lake env lean ../scripts/m8c_checks.lean` (kapanışlar, aksiyomlar, TYPECONST, Box↔Sharp tipleri).
4. mkneg + neg_P, neg_N1, neg_N2: `m8c_util.py mkneg` Statement ve köprü metinlerini tek dosyada birleştirir
   (`import Mathlib` + `import Goldbach.Final`; Statement metni satır içi, `import Goldbach.Statement` düşer); P değişmemiş,
   N1 Statement kısmında "22 / 5"→"21 / 5", N2 "4 * 10 ^ 18"→"4 * 10 ^ 17". Dosyalar results_big altındadır, kütüphaneye
   girmez; `lake env lean <dosya>` ile derlenir.
5. lc_Statement, lc_StatementBridge, lc_BoxSharpParams: `lake env <toolchain>/bin/leanchecker.exe -v <Modül>`;
   rs_root: `lake env lean --run ../scripts/m8b_root_replay.lean Goldbach` (kök; leanchecker'ın önek genişletmesi nedeniyle,
   M8b'deki gibi).
6. Oyuncak proje: code/m8c_toy → <data>/cache/m8c_toy/faz5_M8c-<STAMP>/ kopyalanır; toy_build `lake build`
   (M8cToy.Bad: `set_option debug.skipKernelTC true in` + `addDecl` ile `M8cToy.bad : False := True.intro`; seçenek bu
   toolchain'de var: src/lean/Lean/Environment.lean:76); toy_lc_Bad, toy_lc_Good: `leanchecker -v`; toy_rs_Bad, toy_rs_Good:
   m8b_root_replay.lean; toy_noskip: aynı addDecl seçeneksiz (`lake env lean extra/BadNoSkip.lean`).
7. provenance: `m8c_util.py provenance` — .lake/packages/*/.lake/build altındaki her .olean'ın sha256'sı (TSV results_big'de),
   özet (paket başına sayı, bayt, sıralı listenin sha256'sı, mtime aralığı) ve cache kanıtı (~/.cache/mathlib/*.ltar mtime
   penceresi; doğrudan komut kaydı yok; pencereye düşmezse "bilinmiyor").
8. Bitiş: kaynak ağacı yeniden hash; .lake/build yeniden hash ve M8b listesiyle karşılaştırma; metrikler `m8c_util.py metrics`.
Bellek: mem_sampler.ps1 (2 s), yalnız bilgi. Tek koşu sınırı: RUN_LIMIT_S = 6900 s (her adımdan önce denetlenir; aşılırsa
çıkış 124). Kayıt sırasında kaynak dosyası yazılmaz; `python -c`, heredoc, `sed -i`, /tmp kullanılmaz.

## Başarı ölçütleri (metrics.json → criteria; anahtarlar bu listeyle birebir aynı ve aynı sırada)
- **a_prereg_sha**: prereg.md'nin sha256'sı prereg_sha256.txt'deki değerle aynı (kayıt başında).
- **b_old_olean_start**: kayıt başında .lake/build'deki 128 eski Goldbach .olean'ının (`./lib/lean/Goldbach/**.olean`, kök hariç)
  sha256'sı M8b build_sha256_end.txt (869df27a…) ile aynı, sayı tam 128.
- **c_old_sources_unchanged** (critic K2): M8b sources_sha256_end.txt'deki 141 yolun hepsi kayıt başındaki kaynak listesinde aynı
  sha ile var; tek fark `code/lean/Goldbach.lean` ve bu dosyanın ilk 128 satırının sha256'sı M8b kök sha'sına eşit.
- **d_new_sources_forbidden_tokens**: üç yeni dosyada (yorumlar çıkarılınca) `sorry|admit|native_decide|axiom` 0.
- **e_builds**: build_Statement, build_StatementBridge, build_BoxSharpParams, build_root, elab_Statement, elab_StatementBridge,
  elab_BoxSharpParams: hepsi exit 0, hata satırı 0 (`error:`, `error(`, `<dosya>:<s>:<k>: error`), "declaration uses 'sorry'" 0.
- **f_statement_imports**: Statement.lean'in import satırları tam olarak ["import Mathlib"]; modül verisindeki importlar ⊆ {Init, Mathlib}.
- **g_statement_closure**: `Goldbach.Statement` modülünün bütün sabitlerinden başlayan iki kapanışta (i) "statement" kapanışı
  (tipler + tanım değerleri + tümevarımlı tiplerin kurucuları, teorem ispatları HARİÇ), (ii) "full" kapanış (ispatlar dahil):
  kök bileşeni `Goldbach` olan ad 0 ve adı `Goldbach` ile başlayan, `Goldbach.Statement` dışındaki bir modülden gelen sabit 0;
  checks exit 0.
- **h_statement_closure_negctrl**: aynı sayım `Goldbach.Final.final_theoremA`'nın statement kapanışında > 0 (aracın Goldbach
  sabitlerini gördüğünün negatif kontrolü).
- **i_bridge_typeconst_axioms**: `StatementBridge.mainTheorem_holds` ve `StatementBridge.corollary_holds` için `collectAxioms` ve
  `#print axioms` ⊆ {propext, Classical.choice, Quot.sound}; tipleri tam olarak `Statement.mainTheorem` / `Statement.corollary`
  sabitleri (TYPECONST).
- **j_bridge_negtest**: P exit 0 ve hata satırı 0; N1 ve N2'de değiştirme sayısı ≥ 1, exit ≠ 0, hata satırı > 0 ve bütün hata
  satırları köprü kısmında (satır no ≥ köprünün ilk satırı). Beklenen hata: köprü teoremlerinde tip uyuşmazlığı; metin kayda alınır.
- **k_dependency_closure_csv**: `final_theoremA`'nın full kapanışındaki, adı `Goldbach` ile başlayan modüllerden gelen sabitler
  modül, tür, ad olarak closure_final_theoremA_consts.csv'ye ve modül başına sayımlar closure_final_theoremA_by_module.csv'ye
  yazıldı; satır sayısı = checks'teki goldbach_module_consts > 0 ve `Goldbach.Final.final_theoremA` listede.
- **l_paper_only_absent**: paper/sections/s11_lean.tex, Tablo tab:lean'in "Paper only" bloğundaki (`\bottomrule`'a kadar;
  "paper only" ve "script" satırları) `\texttt{…}` adlarından hiçbiri kapanışta yok (tam ad ya da `.ad` soneki). BEYAN: geliştirme
  okumasında bu blokta `\texttt` adı yok; ölçüt bu durumda boş kümeye uygulanır ve ad sayısı (0) raporlanır; anlamlı denetim m'dir.
- **m_proxy_absent**: şu adlar (tam eşitlik) kapanışta YOK: Goldbach.D1_BMOR, Goldbach.D1_BMOR_imp_D1_used, Goldbach.TheoremA_final,
  Goldbach.CorollaryC_final, Goldbach.theoremA_final_of_used, Goldbach.corollaryC_final_of_used,
  Goldbach.Elementary.theoremA_of_propKstar, Goldbach.TheoremA_statement, Goldbach.C_A_v11.
- **n_closure_negctrl**: kapanışta olduğu bilinen adlar bulunur: Goldbach.Analytic.LowOrder.theoremA_used_holds,
  …LowOrder.propKstar_analytic_holds, Goldbach.Elementary.theoremA_used_of_propKstar, Goldbach.D1_used (tam ad); ve aynı adların
  son bileşeni l'deki sonek eşleyicisiyle de bulunur.
- **o_boxsharp**: `Goldbach.BoxSharpParams.{kapU_eq_kap, lamU_eq_lam, NstarU_eq_Nst, kapmU_eq_kapm, cbarU_eq_cbar}` kanıtlı,
  tipleri tam olarak `Goldbach.Cert.Box.X = Goldbach.Cert.Sharp.Y` (X, Y sırasıyla kapU/kap, lamU/lam, NstarU/Nst, kapmU/kapm,
  cbarU/cbar), aksiyomlar standart üçlü. Kanıtlar `rfl` (κ, λ, N_*) ve `norm_num` (κ₋, c̄).
- **p_leanchecker_new**: üç yeni modülün her birinde leanchecker exit 0, stderr boş, stdout tam olarak ["replaying <Modül>"];
  kök betiği exit 0, stderr boş, "M8B_ROOT_OK Goldbach".
- **q_leanchecker_negctrl**: toy_build exit 0 (yanlış teorem kernel denetimsiz .olean'a yazıldı); toy_lc_Bad ve toy_rs_Bad
  exit ≠ 0, stderr dolu ve "declaration type mismatch" içerir; toy_lc_Good ve toy_rs_Good exit 0, stderr boş; toy_noskip exit ≠ 0.
- **r_provenance**: provenance adımı exit 0; Mathlib .olean sayısı > 0; cache kanıtı alanı dolu (değer "cache (çıkarım)" ya da
  "bilinmiyor" olabilir; değer ölçüt değildir, raporlanır).
- **s_old_olean_end**: kayıt sonunda 128 eski .olean M8b listesiyle aynı.
- **t_sources_start_eq_end**: kaynak ağacı (Goldbach .lean, lakefile, manifest, toolchain, M8b/M8c betikleri, code/m8c_toy,
  s11_lean.tex) kayıt başı = sonu.
all_success_criteria = a…t'nin hepsi. Ayrıca bilgi (ölçüt değil): kök ve yeni modüller dışında değişen .lake/build dosyaları,
eklenen dosyalar, s11 tablosunun Lean satırlarındaki adların kapanışta olup olmadığı, paper-only maddeleriyle anlamca ilgili
Lean adları (Goldbach.Cert.ce_le, cLambda_le, cLambda_partial, Analytic.L11Hyp, L11_statement_holds) kapanışta mı, bellek, süreler.

## Kapsam dışı
`--fresh`, `lake check`, lean4lean, nanoda (görev metni). Mathlib bildirimleri yeniden oynatılmaz.

## Başarısızlık
Bir ölçüt false çıkarsa sonuç olduğu gibi raporlanır; Lean kaynağı kayıttan sonra düzeltilirse yeni zaman damgalı kayıt açılır,
bu klasör silinmez.
