# Ön kayıt — faz5_docfix / docfix2 (Statement.lean ve StatementBridge.lean doc-string düzeltmesi; critic 20261130-1810 C1)

Kayıttan önce yazıldı (2026-11-30 17:19); sha256'sı prereg_sha256.txt'ye yazılır, kayıt betiği doğrular.
Deterministik; seed=0 yalnız kaydedilir. Ölçütler orchestrator görev metnindeki (a)–(f) ile aynıdır.
(Not: results/faz5_docfix/20261127-150348 ayrı, daha eski bir doc-fix turudur; bu tur onun betiklerini kullanmaz.)

## Değişiklik (kayıttan önce yapıldı, Edit aracıyla; kayıt sırasında kaynak yazılmaz)
- Eski kopyalar: <data>/cache/docfix2/old_v8_1/ (Statement.lean caba0916…7e1c,
  StatementBridge.lean a4b62fd8…7952 = dondurma manifesti results/freeze_lean_v8_1/20261130-164827/sources_sha256.txt).
- Statement.lean: "Theorems 2.1 and 2.2 of the paper" → "Inputs A and B of the paper" (:10, :65, :122);
  "of Theorem 2.1/2.2" → "of Input A/B" (:73, :85, :91); "**Theorem 2.1/2.2** of the paper" → "**Input A/B** of the paper"
  (:95, :111); :4 "written from scratch on top of Mathlib only" → "written directly on top of Mathlib only";
  :6 "defines, from scratch," → "defines, directly in terms of Mathlib," (satır kırılımı yeniden düzenlendi).
  Numaralar paper_staging/20261130-1659-v8.1 .aux ile denetlendi: hyp:D1 = A, hyp:D2 = B (Section 2), thm:main 1.1,
  cor:all 1.2 (Theorem 1.1 / Corollary 1.2 atıfları değişmedi).
- StatementBridge.lean :8 "from scratch" → "directly in terms of Mathlib"; paragraf satır kırılımı yeniden düzenlendi.
  Dosyada başka numaralı teorem atfı yok (yalnız Theorem 1.1, Corollary 1.2; doğru).
- Kod (yorum dışı token) değişmedi; başka dosyaya dokunulmadı. Hypotheses.lean bu turda değişmez.

## Duman testi (kayıttan önce; results'a girmedi, <data>/cache/docfix2/smoke)
- docfix2_util.py strip: Statement yorumsuz sha eski = yeni = 04ccd73d…eca0; StatementBridge eski = yeni.
- Kaynak ağacı dondurma manifestiyle karşılaştırıldı: 140 dosya, yalnız iki düzenlenen dosya farklı.
- .lake/build dondurma build_sha256.txt ile bayt bayt aynı (derleme öncesi).
Lean derlemesi duman testinde YAPILMADI (kayıtta yapılır).

## Kayıt komutu
`bash code/scripts/faz5_docfix2_run.sh --run results/faz5_docfix/20261130-171929 --seed 0` (proje kökünden).
Ardından ayrı komutla dondurma: `<data>/venv/Scripts/python.exe -B code/scripts/freeze_lean_v8_1.py --seed 0`
(betik değişmeden; yeni zaman damgalı arşiv frozen/lean_v8_1/ altına, eski arşiv silinmez).

## Başarı ölçütleri (metrics.json → criteria; hepsi tutmalı)
- **a_comment_only**: prereg sha doğru; eski kopyaların tam sha'sı dondurma manifestindekiyle aynı; kural R1–R5
  (statement_hash.py lean_rule) ile Statement.lean yorumsuz sha eski ve yeni = 04ccd73dbd8d27c5e5eb2bc771abeeea01f77a54adfb02371c289631fa1eeca0;
  StatementBridge.lean yorumsuz sha eski = yeni; iki dosyanın tam sha'sı değişti; code/lean altında başka dosya
  dondurmaya göre değişmedi / eklenmedi; kaynak ağacı kayıt başı = sonu.
- **b_incremental_build**: üç lake build adımı exit 0, hata 0, sorry 0; "Built" satırlarındaki modüller tam olarak
  {Goldbach.Statement, Goldbach.StatementBridge, Goldbach}; kayıt başında .lake/build dondurma build_sha256.txt ile aynı;
  kayıt sonunda 132 .olean, Statement/StatementBridge/kök dışındaki 129 .olean dondurma manifestiyle aynı sha; Statement.olean
  değişti; .lake/build'de değişen her dosya yalnız Statement.*, StatementBridge.* ya da kök Goldbach.* (lib/lean, ir).
- **c_leanchecker**: `leanchecker -v Goldbach.Statement` ve `Goldbach.StatementBridge`: exit 0, stderr boş, stdout tam olarak
  "replaying <Modül>"; kök: m8b_root_replay.lean exit 0, stderr boş, "M8B_ROOT_OK Goldbach".
- **d_print_axioms**: docfix2_axioms.lean exit 0, hata 0; Goldbach.Final.final_theoremA, StatementBridge.mainTheorem_holds,
  StatementBridge.corollary_holds için `#print axioms` ⊆ {propext, Classical.choice, Quot.sound}.
- **e_negative_tests**: m8c_util.py mkneg (değişmedi) ile yeni metinden P, N1 (22 / 5 → 21 / 5), N2 (4 * 10 ^ 18 → 4 * 10 ^ 17):
  P exit 0 hata 0; N1 ve N2 değiştirme ≥ 1, exit ≠ 0, hata > 0, bütün hatalar köprü bölümünde.
- (f) bilgi ve kayıt: yeni tam sha'lar, yorumsuz sha'lar, yeni dondurma arşivi yolu ve sha'sı (freeze kaydının metrics.json'u).
Herhangi bir ölçüt false → FAILED.txt, dur, raporla; kod değiştirilmez.
