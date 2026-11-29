import research.A113918Six.Table

namespace ZeroSplit.BaseSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part1_checked : part1.every (check 6 table) = true :=
  by rfl

private theorem part2_checked : part2.every (check 6 table) = true :=
  by rfl

private theorem part3_checked : part3.every (check 6 table) = true :=
  node_checked part1_checked (by rfl) part2_checked

private theorem part4_checked : part4.every (check 6 table) = true :=
  by rfl

private theorem part5_checked : part5.every (check 6 table) = true :=
  by rfl

private theorem part6_checked : part6.every (check 6 table) = true :=
  node_checked part4_checked (by rfl) part5_checked

private theorem part7_checked : part7.every (check 6 table) = true :=
  node_checked part3_checked (by rfl) part6_checked

private theorem part8_checked : part8.every (check 6 table) = true :=
  by rfl

private theorem part9_checked : part9.every (check 6 table) = true :=
  by rfl

private theorem part10_checked : part10.every (check 6 table) = true :=
  node_checked part8_checked (by rfl) part9_checked

private theorem part11_checked : part11.every (check 6 table) = true :=
  by rfl

private theorem part12_checked : part12.every (check 6 table) = true :=
  by rfl

private theorem part13_checked : part13.every (check 6 table) = true :=
  node_checked part11_checked (by rfl) part12_checked

private theorem part14_checked : part14.every (check 6 table) = true :=
  node_checked part10_checked (by rfl) part13_checked

private theorem part15_checked : part15.every (check 6 table) = true :=
  node_checked part7_checked (by rfl) part14_checked

private theorem part16_checked : part16.every (check 6 table) = true :=
  by rfl

private theorem part17_checked : part17.every (check 6 table) = true :=
  by rfl

private theorem part18_checked : part18.every (check 6 table) = true :=
  node_checked part16_checked (by rfl) part17_checked

private theorem part19_checked : part19.every (check 6 table) = true :=
  by rfl

private theorem part20_checked : part20.every (check 6 table) = true :=
  by rfl

private theorem part21_checked : part21.every (check 6 table) = true :=
  node_checked part19_checked (by rfl) part20_checked

private theorem part22_checked : part22.every (check 6 table) = true :=
  node_checked part18_checked (by rfl) part21_checked

private theorem part23_checked : part23.every (check 6 table) = true :=
  by rfl

private theorem part24_checked : part24.every (check 6 table) = true :=
  by rfl

private theorem part25_checked : part25.every (check 6 table) = true :=
  node_checked part23_checked (by rfl) part24_checked

private theorem part26_checked : part26.every (check 6 table) = true :=
  by rfl

private theorem part27_checked : part27.every (check 6 table) = true :=
  by rfl

private theorem part28_checked : part28.every (check 6 table) = true :=
  node_checked part26_checked (by rfl) part27_checked

private theorem part29_checked : part29.every (check 6 table) = true :=
  node_checked part25_checked (by rfl) part28_checked

private theorem part30_checked : part30.every (check 6 table) = true :=
  node_checked part22_checked (by rfl) part29_checked

private theorem part31_checked : part31.every (check 6 table) = true :=
  node_checked part15_checked (by rfl) part30_checked

private theorem part32_checked : part32.every (check 6 table) = true :=
  by rfl

private theorem part33_checked : part33.every (check 6 table) = true :=
  by rfl

private theorem part34_checked : part34.every (check 6 table) = true :=
  node_checked part32_checked (by rfl) part33_checked

private theorem part35_checked : part35.every (check 6 table) = true :=
  by rfl

private theorem part36_checked : part36.every (check 6 table) = true :=
  by rfl

private theorem part37_checked : part37.every (check 6 table) = true :=
  node_checked part35_checked (by rfl) part36_checked

private theorem part38_checked : part38.every (check 6 table) = true :=
  node_checked part34_checked (by rfl) part37_checked

private theorem part39_checked : part39.every (check 6 table) = true :=
  by rfl

private theorem part40_checked : part40.every (check 6 table) = true :=
  by rfl

private theorem part41_checked : part41.every (check 6 table) = true :=
  node_checked part39_checked (by rfl) part40_checked

private theorem part42_checked : part42.every (check 6 table) = true :=
  by rfl

private theorem part43_checked : part43.every (check 6 table) = true :=
  by rfl

private theorem part44_checked : part44.every (check 6 table) = true :=
  node_checked part42_checked (by rfl) part43_checked

private theorem part45_checked : part45.every (check 6 table) = true :=
  node_checked part41_checked (by rfl) part44_checked

private theorem part46_checked : part46.every (check 6 table) = true :=
  node_checked part38_checked (by rfl) part45_checked

private theorem part47_checked : part47.every (check 6 table) = true :=
  by rfl

private theorem part48_checked : part48.every (check 6 table) = true :=
  by rfl

private theorem part49_checked : part49.every (check 6 table) = true :=
  node_checked part47_checked (by rfl) part48_checked

private theorem part50_checked : part50.every (check 6 table) = true :=
  by rfl

private theorem part51_checked : part51.every (check 6 table) = true :=
  by rfl

private theorem part52_checked : part52.every (check 6 table) = true :=
  node_checked part50_checked (by rfl) part51_checked

private theorem part53_checked : part53.every (check 6 table) = true :=
  node_checked part49_checked (by rfl) part52_checked

private theorem part54_checked : part54.every (check 6 table) = true :=
  by rfl

private theorem part55_checked : part55.every (check 6 table) = true :=
  by rfl

private theorem part56_checked : part56.every (check 6 table) = true :=
  node_checked part54_checked (by rfl) part55_checked

private theorem part57_checked : part57.every (check 6 table) = true :=
  by rfl

private theorem part58_checked : part58.every (check 6 table) = true :=
  by rfl

private theorem part59_checked : part59.every (check 6 table) = true :=
  node_checked part57_checked (by rfl) part58_checked

private theorem part60_checked : part60.every (check 6 table) = true :=
  node_checked part56_checked (by rfl) part59_checked

private theorem part61_checked : part61.every (check 6 table) = true :=
  node_checked part53_checked (by rfl) part60_checked

private theorem part62_checked : part62.every (check 6 table) = true :=
  node_checked part46_checked (by rfl) part61_checked

private theorem part63_checked : part63.every (check 6 table) = true :=
  node_checked part31_checked (by rfl) part62_checked

private theorem part64_checked : part64.every (check 6 table) = true :=
  by rfl

private theorem part65_checked : part65.every (check 6 table) = true :=
  by rfl

private theorem part66_checked : part66.every (check 6 table) = true :=
  node_checked part64_checked (by rfl) part65_checked

private theorem part67_checked : part67.every (check 6 table) = true :=
  by rfl

private theorem part68_checked : part68.every (check 6 table) = true :=
  by rfl

private theorem part69_checked : part69.every (check 6 table) = true :=
  node_checked part67_checked (by rfl) part68_checked

private theorem part70_checked : part70.every (check 6 table) = true :=
  node_checked part66_checked (by rfl) part69_checked

private theorem part71_checked : part71.every (check 6 table) = true :=
  by rfl

private theorem part72_checked : part72.every (check 6 table) = true :=
  by rfl

private theorem part73_checked : part73.every (check 6 table) = true :=
  node_checked part71_checked (by rfl) part72_checked

private theorem part74_checked : part74.every (check 6 table) = true :=
  by rfl

private theorem part75_checked : part75.every (check 6 table) = true :=
  by rfl

private theorem part76_checked : part76.every (check 6 table) = true :=
  node_checked part74_checked (by rfl) part75_checked

private theorem part77_checked : part77.every (check 6 table) = true :=
  node_checked part73_checked (by rfl) part76_checked

private theorem part78_checked : part78.every (check 6 table) = true :=
  node_checked part70_checked (by rfl) part77_checked

private theorem part79_checked : part79.every (check 6 table) = true :=
  by rfl

private theorem part80_checked : part80.every (check 6 table) = true :=
  by rfl

private theorem part81_checked : part81.every (check 6 table) = true :=
  node_checked part79_checked (by rfl) part80_checked

private theorem part82_checked : part82.every (check 6 table) = true :=
  by rfl

private theorem part83_checked : part83.every (check 6 table) = true :=
  by rfl

private theorem part84_checked : part84.every (check 6 table) = true :=
  node_checked part82_checked (by rfl) part83_checked

private theorem part85_checked : part85.every (check 6 table) = true :=
  node_checked part81_checked (by rfl) part84_checked

private theorem part86_checked : part86.every (check 6 table) = true :=
  by rfl

private theorem part87_checked : part87.every (check 6 table) = true :=
  by rfl

private theorem part88_checked : part88.every (check 6 table) = true :=
  node_checked part86_checked (by rfl) part87_checked

private theorem part89_checked : part89.every (check 6 table) = true :=
  by rfl

private theorem part90_checked : part90.every (check 6 table) = true :=
  by rfl

private theorem part91_checked : part91.every (check 6 table) = true :=
  node_checked part89_checked (by rfl) part90_checked

private theorem part92_checked : part92.every (check 6 table) = true :=
  node_checked part88_checked (by rfl) part91_checked

private theorem part93_checked : part93.every (check 6 table) = true :=
  node_checked part85_checked (by rfl) part92_checked

private theorem part94_checked : part94.every (check 6 table) = true :=
  node_checked part78_checked (by rfl) part93_checked

private theorem part95_checked : part95.every (check 6 table) = true :=
  by rfl

private theorem part96_checked : part96.every (check 6 table) = true :=
  by rfl

private theorem part97_checked : part97.every (check 6 table) = true :=
  node_checked part95_checked (by rfl) part96_checked

private theorem part98_checked : part98.every (check 6 table) = true :=
  by rfl

private theorem part99_checked : part99.every (check 6 table) = true :=
  by rfl

private theorem part100_checked : part100.every (check 6 table) = true :=
  node_checked part98_checked (by rfl) part99_checked

private theorem part101_checked : part101.every (check 6 table) = true :=
  node_checked part97_checked (by rfl) part100_checked

private theorem part102_checked : part102.every (check 6 table) = true :=
  by rfl

private theorem part103_checked : part103.every (check 6 table) = true :=
  by rfl

private theorem part104_checked : part104.every (check 6 table) = true :=
  node_checked part102_checked (by rfl) part103_checked

private theorem part105_checked : part105.every (check 6 table) = true :=
  by rfl

private theorem part106_checked : part106.every (check 6 table) = true :=
  by rfl

private theorem part107_checked : part107.every (check 6 table) = true :=
  node_checked part105_checked (by rfl) part106_checked

private theorem part108_checked : part108.every (check 6 table) = true :=
  node_checked part104_checked (by rfl) part107_checked

private theorem part109_checked : part109.every (check 6 table) = true :=
  node_checked part101_checked (by rfl) part108_checked

private theorem part110_checked : part110.every (check 6 table) = true :=
  by rfl

private theorem part111_checked : part111.every (check 6 table) = true :=
  by rfl

private theorem part112_checked : part112.every (check 6 table) = true :=
  node_checked part110_checked (by rfl) part111_checked

private theorem part113_checked : part113.every (check 6 table) = true :=
  by rfl

private theorem part114_checked : part114.every (check 6 table) = true :=
  by rfl

private theorem part115_checked : part115.every (check 6 table) = true :=
  node_checked part113_checked (by rfl) part114_checked

private theorem part116_checked : part116.every (check 6 table) = true :=
  node_checked part112_checked (by rfl) part115_checked

private theorem part117_checked : part117.every (check 6 table) = true :=
  by rfl

private theorem part118_checked : part118.every (check 6 table) = true :=
  by rfl

private theorem part119_checked : part119.every (check 6 table) = true :=
  node_checked part117_checked (by rfl) part118_checked

private theorem part120_checked : part120.every (check 6 table) = true :=
  by rfl

private theorem part121_checked : part121.every (check 6 table) = true :=
  by rfl

private theorem part122_checked : part122.every (check 6 table) = true :=
  node_checked part120_checked (by rfl) part121_checked

private theorem part123_checked : part123.every (check 6 table) = true :=
  node_checked part119_checked (by rfl) part122_checked

private theorem part124_checked : part124.every (check 6 table) = true :=
  node_checked part116_checked (by rfl) part123_checked

private theorem part125_checked : part125.every (check 6 table) = true :=
  node_checked part109_checked (by rfl) part124_checked

private theorem part126_checked : part126.every (check 6 table) = true :=
  node_checked part94_checked (by rfl) part125_checked

private theorem part127_checked : part127.every (check 6 table) = true :=
  node_checked part63_checked (by rfl) part126_checked

private theorem part128_checked : part128.every (check 6 table) = true :=
  by rfl

private theorem part129_checked : part129.every (check 6 table) = true :=
  by rfl

private theorem part130_checked : part130.every (check 6 table) = true :=
  node_checked part128_checked (by rfl) part129_checked

private theorem part131_checked : part131.every (check 6 table) = true :=
  by rfl

private theorem part132_checked : part132.every (check 6 table) = true :=
  by rfl

private theorem part133_checked : part133.every (check 6 table) = true :=
  node_checked part131_checked (by rfl) part132_checked

private theorem part134_checked : part134.every (check 6 table) = true :=
  node_checked part130_checked (by rfl) part133_checked

private theorem part135_checked : part135.every (check 6 table) = true :=
  by rfl

private theorem part136_checked : part136.every (check 6 table) = true :=
  by rfl

private theorem part137_checked : part137.every (check 6 table) = true :=
  node_checked part135_checked (by rfl) part136_checked

private theorem part138_checked : part138.every (check 6 table) = true :=
  by rfl

private theorem part139_checked : part139.every (check 6 table) = true :=
  by rfl

private theorem part140_checked : part140.every (check 6 table) = true :=
  node_checked part138_checked (by rfl) part139_checked

private theorem part141_checked : part141.every (check 6 table) = true :=
  node_checked part137_checked (by rfl) part140_checked

private theorem part142_checked : part142.every (check 6 table) = true :=
  node_checked part134_checked (by rfl) part141_checked

private theorem part143_checked : part143.every (check 6 table) = true :=
  by rfl

private theorem part144_checked : part144.every (check 6 table) = true :=
  by rfl

private theorem part145_checked : part145.every (check 6 table) = true :=
  node_checked part143_checked (by rfl) part144_checked

private theorem part146_checked : part146.every (check 6 table) = true :=
  by rfl

private theorem part147_checked : part147.every (check 6 table) = true :=
  by rfl

private theorem part148_checked : part148.every (check 6 table) = true :=
  node_checked part146_checked (by rfl) part147_checked

private theorem part149_checked : part149.every (check 6 table) = true :=
  node_checked part145_checked (by rfl) part148_checked

private theorem part150_checked : part150.every (check 6 table) = true :=
  by rfl

private theorem part151_checked : part151.every (check 6 table) = true :=
  by rfl

private theorem part152_checked : part152.every (check 6 table) = true :=
  node_checked part150_checked (by rfl) part151_checked

private theorem part153_checked : part153.every (check 6 table) = true :=
  by rfl

private theorem part154_checked : part154.every (check 6 table) = true :=
  by rfl

private theorem part155_checked : part155.every (check 6 table) = true :=
  node_checked part153_checked (by rfl) part154_checked

private theorem part156_checked : part156.every (check 6 table) = true :=
  node_checked part152_checked (by rfl) part155_checked

private theorem part157_checked : part157.every (check 6 table) = true :=
  node_checked part149_checked (by rfl) part156_checked

private theorem part158_checked : part158.every (check 6 table) = true :=
  node_checked part142_checked (by rfl) part157_checked

private theorem part159_checked : part159.every (check 6 table) = true :=
  by rfl

private theorem part160_checked : part160.every (check 6 table) = true :=
  by rfl

private theorem part161_checked : part161.every (check 6 table) = true :=
  node_checked part159_checked (by rfl) part160_checked

private theorem part162_checked : part162.every (check 6 table) = true :=
  by rfl

private theorem part163_checked : part163.every (check 6 table) = true :=
  by rfl

private theorem part164_checked : part164.every (check 6 table) = true :=
  node_checked part162_checked (by rfl) part163_checked

private theorem part165_checked : part165.every (check 6 table) = true :=
  node_checked part161_checked (by rfl) part164_checked

private theorem part166_checked : part166.every (check 6 table) = true :=
  by rfl

private theorem part167_checked : part167.every (check 6 table) = true :=
  by rfl

private theorem part168_checked : part168.every (check 6 table) = true :=
  node_checked part166_checked (by rfl) part167_checked

private theorem part169_checked : part169.every (check 6 table) = true :=
  by rfl

private theorem part170_checked : part170.every (check 6 table) = true :=
  by rfl

private theorem part171_checked : part171.every (check 6 table) = true :=
  node_checked part169_checked (by rfl) part170_checked

private theorem part172_checked : part172.every (check 6 table) = true :=
  node_checked part168_checked (by rfl) part171_checked

private theorem part173_checked : part173.every (check 6 table) = true :=
  node_checked part165_checked (by rfl) part172_checked

private theorem part174_checked : part174.every (check 6 table) = true :=
  by rfl

private theorem part175_checked : part175.every (check 6 table) = true :=
  by rfl

private theorem part176_checked : part176.every (check 6 table) = true :=
  node_checked part174_checked (by rfl) part175_checked

private theorem part177_checked : part177.every (check 6 table) = true :=
  by rfl

private theorem part178_checked : part178.every (check 6 table) = true :=
  by rfl

private theorem part179_checked : part179.every (check 6 table) = true :=
  node_checked part177_checked (by rfl) part178_checked

private theorem part180_checked : part180.every (check 6 table) = true :=
  node_checked part176_checked (by rfl) part179_checked

private theorem part181_checked : part181.every (check 6 table) = true :=
  by rfl

private theorem part182_checked : part182.every (check 6 table) = true :=
  by rfl

private theorem part183_checked : part183.every (check 6 table) = true :=
  node_checked part181_checked (by rfl) part182_checked

private theorem part184_checked : part184.every (check 6 table) = true :=
  by rfl

private theorem part185_checked : part185.every (check 6 table) = true :=
  by rfl

private theorem part186_checked : part186.every (check 6 table) = true :=
  node_checked part184_checked (by rfl) part185_checked

private theorem part187_checked : part187.every (check 6 table) = true :=
  node_checked part183_checked (by rfl) part186_checked

private theorem part188_checked : part188.every (check 6 table) = true :=
  node_checked part180_checked (by rfl) part187_checked

private theorem part189_checked : part189.every (check 6 table) = true :=
  node_checked part173_checked (by rfl) part188_checked

private theorem part190_checked : part190.every (check 6 table) = true :=
  node_checked part158_checked (by rfl) part189_checked

private theorem part191_checked : part191.every (check 6 table) = true :=
  by rfl

private theorem part192_checked : part192.every (check 6 table) = true :=
  by rfl

private theorem part193_checked : part193.every (check 6 table) = true :=
  node_checked part191_checked (by rfl) part192_checked

private theorem part194_checked : part194.every (check 6 table) = true :=
  by rfl

private theorem part195_checked : part195.every (check 6 table) = true :=
  by rfl

private theorem part196_checked : part196.every (check 6 table) = true :=
  node_checked part194_checked (by rfl) part195_checked

private theorem part197_checked : part197.every (check 6 table) = true :=
  node_checked part193_checked (by rfl) part196_checked

private theorem part198_checked : part198.every (check 6 table) = true :=
  by rfl

private theorem part199_checked : part199.every (check 6 table) = true :=
  by rfl

private theorem part200_checked : part200.every (check 6 table) = true :=
  node_checked part198_checked (by rfl) part199_checked

private theorem part201_checked : part201.every (check 6 table) = true :=
  by rfl

private theorem part202_checked : part202.every (check 6 table) = true :=
  by rfl

private theorem part203_checked : part203.every (check 6 table) = true :=
  node_checked part201_checked (by rfl) part202_checked

private theorem part204_checked : part204.every (check 6 table) = true :=
  node_checked part200_checked (by rfl) part203_checked

private theorem part205_checked : part205.every (check 6 table) = true :=
  node_checked part197_checked (by rfl) part204_checked

private theorem part206_checked : part206.every (check 6 table) = true :=
  by rfl

private theorem part207_checked : part207.every (check 6 table) = true :=
  by rfl

private theorem part208_checked : part208.every (check 6 table) = true :=
  node_checked part206_checked (by rfl) part207_checked

private theorem part209_checked : part209.every (check 6 table) = true :=
  by rfl

private theorem part210_checked : part210.every (check 6 table) = true :=
  by rfl

private theorem part211_checked : part211.every (check 6 table) = true :=
  node_checked part209_checked (by rfl) part210_checked

private theorem part212_checked : part212.every (check 6 table) = true :=
  node_checked part208_checked (by rfl) part211_checked

private theorem part213_checked : part213.every (check 6 table) = true :=
  by rfl

private theorem part214_checked : part214.every (check 6 table) = true :=
  by rfl

private theorem part215_checked : part215.every (check 6 table) = true :=
  node_checked part213_checked (by rfl) part214_checked

private theorem part216_checked : part216.every (check 6 table) = true :=
  by rfl

private theorem part217_checked : part217.every (check 6 table) = true :=
  by rfl

private theorem part218_checked : part218.every (check 6 table) = true :=
  node_checked part216_checked (by rfl) part217_checked

private theorem part219_checked : part219.every (check 6 table) = true :=
  node_checked part215_checked (by rfl) part218_checked

private theorem part220_checked : part220.every (check 6 table) = true :=
  node_checked part212_checked (by rfl) part219_checked

private theorem part221_checked : part221.every (check 6 table) = true :=
  node_checked part205_checked (by rfl) part220_checked

private theorem part222_checked : part222.every (check 6 table) = true :=
  by rfl

private theorem part223_checked : part223.every (check 6 table) = true :=
  by rfl

private theorem part224_checked : part224.every (check 6 table) = true :=
  node_checked part222_checked (by rfl) part223_checked

private theorem part225_checked : part225.every (check 6 table) = true :=
  by rfl

private theorem part226_checked : part226.every (check 6 table) = true :=
  by rfl

private theorem part227_checked : part227.every (check 6 table) = true :=
  node_checked part225_checked (by rfl) part226_checked

private theorem part228_checked : part228.every (check 6 table) = true :=
  node_checked part224_checked (by rfl) part227_checked

private theorem part229_checked : part229.every (check 6 table) = true :=
  by rfl

private theorem part230_checked : part230.every (check 6 table) = true :=
  by rfl

private theorem part231_checked : part231.every (check 6 table) = true :=
  node_checked part229_checked (by rfl) part230_checked

private theorem part232_checked : part232.every (check 6 table) = true :=
  by rfl

private theorem part233_checked : part233.every (check 6 table) = true :=
  by rfl

private theorem part234_checked : part234.every (check 6 table) = true :=
  node_checked part232_checked (by rfl) part233_checked

private theorem part235_checked : part235.every (check 6 table) = true :=
  node_checked part231_checked (by rfl) part234_checked

private theorem part236_checked : part236.every (check 6 table) = true :=
  node_checked part228_checked (by rfl) part235_checked

private theorem part237_checked : part237.every (check 6 table) = true :=
  by rfl

private theorem part238_checked : part238.every (check 6 table) = true :=
  by rfl

private theorem part239_checked : part239.every (check 6 table) = true :=
  node_checked part237_checked (by rfl) part238_checked

private theorem part240_checked : part240.every (check 6 table) = true :=
  by rfl

private theorem part241_checked : part241.every (check 6 table) = true :=
  by rfl

private theorem part242_checked : part242.every (check 6 table) = true :=
  node_checked part240_checked (by rfl) part241_checked

private theorem part243_checked : part243.every (check 6 table) = true :=
  node_checked part239_checked (by rfl) part242_checked

private theorem part244_checked : part244.every (check 6 table) = true :=
  by rfl

private theorem part245_checked : part245.every (check 6 table) = true :=
  by rfl

private theorem part246_checked : part246.every (check 6 table) = true :=
  node_checked part244_checked (by rfl) part245_checked

private theorem part247_checked : part247.every (check 6 table) = true :=
  by rfl

private theorem part248_checked : part248.every (check 6 table) = true :=
  by rfl

private theorem part249_checked : part249.every (check 6 table) = true :=
  node_checked part247_checked (by rfl) part248_checked

private theorem part250_checked : part250.every (check 6 table) = true :=
  node_checked part246_checked (by rfl) part249_checked

private theorem part251_checked : part251.every (check 6 table) = true :=
  node_checked part243_checked (by rfl) part250_checked

private theorem part252_checked : part252.every (check 6 table) = true :=
  node_checked part236_checked (by rfl) part251_checked

private theorem part253_checked : part253.every (check 6 table) = true :=
  node_checked part221_checked (by rfl) part252_checked

private theorem part254_checked : part254.every (check 6 table) = true :=
  node_checked part190_checked (by rfl) part253_checked

theorem part255_checked : part255.every (check 6 table) = true :=
  node_checked part127_checked (by rfl) part254_checked

end ZeroSplit.BaseSix
