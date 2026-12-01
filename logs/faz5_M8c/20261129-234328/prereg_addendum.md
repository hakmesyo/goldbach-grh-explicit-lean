# Ön kayıt eki — faz5_M8c (kayıttan ÖNCE yazıldı; ölçütleri değiştirmez)

Yazıldığı saat: 2026-11-29 23:44 civarı (kesin saat prereg_sha256.txt'deki ikinci satırda, `date` çıktısı).
Neden ayrı dosya: prereg.md'ye eklenecek paragraf (aşağıda) kopyalamadan önce taslağa işlenemedi; prereg.md kopyalandıktan ve
sha'sı alındıktan sonra fark edildi. prereg.md değiştirilmedi.

- Duman testi (kayıt ölçütüne sayılmaz): results/faz5_M8c_smoke/20261129-233527 (`--smoke`: kök derlemesi ve provenance
  atlandı). Tasarım gereği e_builds ve r_provenance false, diğer 18 ölçüt true. Duman testinden sonra tek kod değişikliği:
  code/scripts/faz5_M8c_run.sh kayıt başı karşılaştırmasında da yeni modül adlarını verir (yalnız bilgi alanlarının
  sınıflaması; hiçbir ölçütü etkilemez).
- Resmî metrik negatif testi (kayıttan önce, sentetik girdi): results/faz5_M8c_negtest/20261129-234315 → 21/21 (P: bütün
  ölçütler true; her ölçüt için yalnız o ölçütün girdisi bozulduğunda o ölçüt false ve all_success_criteria false).
