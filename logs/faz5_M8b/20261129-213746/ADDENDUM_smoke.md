# ADDENDUM — ön kayıtta olmayan duman testi klasörü (faz5_M8b)

Yazıldığı saat (`date`): 2026-11-29 22:08:52. Bu not prereg.md'yi değiştirmez; prereg.md sha256 (90d8ff0e…efefc) aynıdır.

- `results/faz5_M8b_smoke/20261129-214003-rootscript_control/` ön kayıtta (prereg.md "Duman testi" bölümü) yazılı
  değildi. Ön kayıt yalnız iki duman testi öngörüyordu (k = 1 ve k = 129: `20261129-213815`, `20261129-213914`).
- İçerik: kök denetim betiği `code/scripts/m8b_root_replay.lean` için pozitif kontrol — boş olmayan bir modül
  (`Goldbach.Basic`) tek başına yeniden oynatıldı:
  `(cd code/lean && lake env lean --run ../scripts/m8b_root_replay.lean Goldbach.Basic)`; exit 0, 14 s,
  new_constants=11, `M8B_ROOT_OK Goldbach.Basic` (o klasördeki log.txt, metrics.json).
- Zaman: 2026-11-29 21:40:03'te başladı, 21:40:17'de bitti (o klasördeki command.txt ve log.txt satırı
  "exit=0 seconds=14 end 2026-11-29 21:40:17"). Ana kayıt bundan sonra, 2026-11-29 21:40:28'de başladı
  (bu klasördeki log.txt ilk satırı, env.txt "record start").
- Eşzamanlı Lean ihlali yok: kontrol koşusu ana kayıt başlamadan bitti; env.txt kayıt başında
  "other lean/lake processes at start: 0" yazıyor.
- Sonucu kayıt ölçütlerine (a)–(f) sayılmaz; yalnız kök betiğin boş olmayan bir modülde sabit yeniden oynattığını gösterir.
