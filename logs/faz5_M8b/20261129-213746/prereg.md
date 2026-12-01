# Ön kayıt — faz5_M8b (leanchecker ile çekirdek yeniden denetimi; iddia kuralı 4)

Yazıldığı saat (`date`): 2026-11-29 21:37:46. Koşudan (duman testi dahil) önce yazıldı. Deterministik; seed yalnız kaydedilir.

## Girdi
- M8a temiz, önbelleksiz sıralı derlemesi: results/faz5_M8a/20261129-204832 (129 modül "Built"; tüm ölçütler true).
  Derleme çıktıları <data>/cache/lean/.lake/build (code/lean/.lake bağlantısı). M8a'dan beri
  yeniden derleme yok; M8b öncesinde ve sırasında .lake/build'e yazılmaz, derleme komutu çalıştırılmaz.
- Modül listesi: M8a build_order.txt (128 modül, CR temizlenmiş, aynı sıra) + en sonda kök `Goldbach` = 129.
  Listede hiçbir modül adı başka bir modül adının bileşen öneki değil (denetlendi: 0 çakışma); kök Goldbach.lean yalnız
  128 `import` satırı içerir, başka satırı yok.

## Komutlar (her modül ayrı süreç, sıralı, eşzamanlı başka Lean süreci yok)
- k = 1..128: `(cd code/lean && lake env <user-home>/.elan/toolchains/leanprover--lean4---v4.35.0/bin/leanchecker.exe -v <Modül>)`.
  Sözdizimi kaynaktan doğrulandı (toolchain src/lean/LeanChecker.lean, `main`/`checkOlean`): bayraklar `-` ile başlayan
  argümanlar, `-v` "replaying <m>" yazdırır; `--fresh` YOK; argüman verilince `replayFromImports m` (modülün kendi
  sabitleri, içe aktarmalarının ortamına çekirdekle yeniden oynatılır). Eski kayıt faz5_clean_check_lc ile aynı biçim.
- k = 129 (kök `Goldbach`): leanchecker, `--fresh` yokken hedef adı ÖNEK olarak genişletir (`target.isPrefixOf m`);
  `leanchecker Goldbach` 129 modülün hepsini tek süreçte paralel görevlerle denetler (görevin yasakladığı toplu çağrı).
  Bu yüzden kök, code/scripts/m8b_root_replay.lean ile denetlenir:
  `(cd code/lean && lake env lean --run ../scripts/m8b_root_replay.lean Goldbach)`. Betikteki `replayFromImports`,
  LeanChecker.lean satır 17–40'ın birebir kopyasıdır (diff: yalnız sabit sayısını yazan bir `IO.println` satırı eklendi);
  arama yolu `checkOlean`'daki gibi kurulur; tek modül, önek genişletmesi yok. Bu, leanchecker'ın modül başına çalıştırdığı
  aynı işlevdir, ama `leanchecker.exe` ikilisi DEĞİLDİR; kayıtta ve raporda böyle yazılır.
- Kayıt betiği: `bash code/scripts/faz5_M8b_check.sh --run <bu klasör> --m8a results/faz5_M8a/20261129-204832 --seed 0`.
  Metrikler: code/scripts/m8b_util.py.

## Duman testi (kayıttan önce, ayrı klasör results/faz5_M8b_smoke/<zaman>/, bu ön kaydın kopyasıyla)
k = 1 (Goldbach.Analytic.CurveSegment) ve k = 129 (kök) ayrı ayrı (`--only 1-1`, `--only 129-129`). Sonuçları kayıt
ölçütlerine sayılmaz; yalnız betiğin çalıştığını gösterir.

## Kayıt başı / sonu
- Kaynak ağacı: code/lean/Goldbach.lean, code/lean/Goldbach/**/*.lean, lakefile.toml, lake-manifest.json,
  lean-toolchain ve M8b betikleri (faz5_M8b_check.sh, m8b_root_replay.lean, m8b_util.py, mem_sampler.ps1) sha256.
- .lake/build altındaki her dosyanın sha256'sı (Goldbach .olean'ları dahil; M8a yalnız Goldbach derledi).
- .lake/packages ve .lake/build altında kayıt başı işaret dosyasından yeni dosya sayısı.
- Bellek: mem_sampler.ps1 (2 s), yalnız bilgi.

## Başarı ölçütü (önceden belirlendi, görev metninden)
(a) 129 modülün hepsi denetlendi, listede yazılan sırayla; (b) her modülde çıkış 0, stderr boş, stdout yalnız beklenen
satırlar (leanchecker: tam olarak "replaying <Modül>"; kök: "replaying Goldbach …", "M8B_ROOT …", "M8B_ROOT_OK Goldbach");
hiçbir çıktı satırında error/problem/exception/panic/sorry yok; (c) Goldbach.Final ve Goldbach.Analytic.Montage kayıtta
adıyla görünür ve geçer; (d) kaynak ağacı hash'leri başta = sonda; (e) .lake/build dosya hash'leri başta = sonda ve
yeni girdi 0; (f) .lake/packages yeni dosya 0. Modül başına süre ve toplam süre kaydedilir.

## Süre ve devam
Tek koşu 2 saati aşmaz: betik sınırı RUN_LIMIT_S = 6900 s; bir modül, kayıt başından beri geçen süre + 150 s > 6900 ise
başlatılmaz, betik çıkış 124 ile durur ve resume_from.txt'ye kaldığı k yazılır. Kalanlar ikinci koşuda (faz5_M8b,
yeni zaman damgalı klasör, adı M8b2 olarak anılır) bu ön kaydın bayt bayt kopyasıyla `--start k` ile sürdürülür; iki
koşunun birleşimi 129/129'u kapsamalıdır ve birleşim ayrıca belgelenir.

## Başarısızlık
İlk başarısız modülde betik durur (çıkış 1); hata aynen stdout_all.txt / stderr_all.txt'de kalır. Lean kaynağı
değiştirilmez; rapor edilir.
