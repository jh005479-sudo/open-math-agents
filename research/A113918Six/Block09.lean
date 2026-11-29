import research.A113918Six.Table

namespace ZeroSplit.BaseSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part2048_checked : part2048.every (check 6 table) = true :=
  by rfl

private theorem part2049_checked : part2049.every (check 6 table) = true :=
  by rfl

private theorem part2050_checked : part2050.every (check 6 table) = true :=
  node_checked part2048_checked (by rfl) part2049_checked

private theorem part2051_checked : part2051.every (check 6 table) = true :=
  by rfl

private theorem part2052_checked : part2052.every (check 6 table) = true :=
  by rfl

private theorem part2053_checked : part2053.every (check 6 table) = true :=
  node_checked part2051_checked (by rfl) part2052_checked

private theorem part2054_checked : part2054.every (check 6 table) = true :=
  node_checked part2050_checked (by rfl) part2053_checked

private theorem part2055_checked : part2055.every (check 6 table) = true :=
  by rfl

private theorem part2056_checked : part2056.every (check 6 table) = true :=
  by rfl

private theorem part2057_checked : part2057.every (check 6 table) = true :=
  node_checked part2055_checked (by rfl) part2056_checked

private theorem part2058_checked : part2058.every (check 6 table) = true :=
  by rfl

private theorem part2059_checked : part2059.every (check 6 table) = true :=
  by rfl

private theorem part2060_checked : part2060.every (check 6 table) = true :=
  node_checked part2058_checked (by rfl) part2059_checked

private theorem part2061_checked : part2061.every (check 6 table) = true :=
  node_checked part2057_checked (by rfl) part2060_checked

private theorem part2062_checked : part2062.every (check 6 table) = true :=
  node_checked part2054_checked (by rfl) part2061_checked

private theorem part2063_checked : part2063.every (check 6 table) = true :=
  by rfl

private theorem part2064_checked : part2064.every (check 6 table) = true :=
  by rfl

private theorem part2065_checked : part2065.every (check 6 table) = true :=
  node_checked part2063_checked (by rfl) part2064_checked

private theorem part2066_checked : part2066.every (check 6 table) = true :=
  by rfl

private theorem part2067_checked : part2067.every (check 6 table) = true :=
  by rfl

private theorem part2068_checked : part2068.every (check 6 table) = true :=
  node_checked part2066_checked (by rfl) part2067_checked

private theorem part2069_checked : part2069.every (check 6 table) = true :=
  node_checked part2065_checked (by rfl) part2068_checked

private theorem part2070_checked : part2070.every (check 6 table) = true :=
  by rfl

private theorem part2071_checked : part2071.every (check 6 table) = true :=
  by rfl

private theorem part2072_checked : part2072.every (check 6 table) = true :=
  node_checked part2070_checked (by rfl) part2071_checked

private theorem part2073_checked : part2073.every (check 6 table) = true :=
  by rfl

private theorem part2074_checked : part2074.every (check 6 table) = true :=
  by rfl

private theorem part2075_checked : part2075.every (check 6 table) = true :=
  node_checked part2073_checked (by rfl) part2074_checked

private theorem part2076_checked : part2076.every (check 6 table) = true :=
  node_checked part2072_checked (by rfl) part2075_checked

private theorem part2077_checked : part2077.every (check 6 table) = true :=
  node_checked part2069_checked (by rfl) part2076_checked

private theorem part2078_checked : part2078.every (check 6 table) = true :=
  node_checked part2062_checked (by rfl) part2077_checked

private theorem part2079_checked : part2079.every (check 6 table) = true :=
  by rfl

private theorem part2080_checked : part2080.every (check 6 table) = true :=
  by rfl

private theorem part2081_checked : part2081.every (check 6 table) = true :=
  node_checked part2079_checked (by rfl) part2080_checked

private theorem part2082_checked : part2082.every (check 6 table) = true :=
  by rfl

private theorem part2083_checked : part2083.every (check 6 table) = true :=
  by rfl

private theorem part2084_checked : part2084.every (check 6 table) = true :=
  node_checked part2082_checked (by rfl) part2083_checked

private theorem part2085_checked : part2085.every (check 6 table) = true :=
  node_checked part2081_checked (by rfl) part2084_checked

private theorem part2086_checked : part2086.every (check 6 table) = true :=
  by rfl

private theorem part2087_checked : part2087.every (check 6 table) = true :=
  by rfl

private theorem part2088_checked : part2088.every (check 6 table) = true :=
  node_checked part2086_checked (by rfl) part2087_checked

private theorem part2089_checked : part2089.every (check 6 table) = true :=
  by rfl

private theorem part2090_checked : part2090.every (check 6 table) = true :=
  by rfl

private theorem part2091_checked : part2091.every (check 6 table) = true :=
  node_checked part2089_checked (by rfl) part2090_checked

private theorem part2092_checked : part2092.every (check 6 table) = true :=
  node_checked part2088_checked (by rfl) part2091_checked

private theorem part2093_checked : part2093.every (check 6 table) = true :=
  node_checked part2085_checked (by rfl) part2092_checked

private theorem part2094_checked : part2094.every (check 6 table) = true :=
  by rfl

private theorem part2095_checked : part2095.every (check 6 table) = true :=
  by rfl

private theorem part2096_checked : part2096.every (check 6 table) = true :=
  node_checked part2094_checked (by rfl) part2095_checked

private theorem part2097_checked : part2097.every (check 6 table) = true :=
  by rfl

private theorem part2098_checked : part2098.every (check 6 table) = true :=
  by rfl

private theorem part2099_checked : part2099.every (check 6 table) = true :=
  node_checked part2097_checked (by rfl) part2098_checked

private theorem part2100_checked : part2100.every (check 6 table) = true :=
  node_checked part2096_checked (by rfl) part2099_checked

private theorem part2101_checked : part2101.every (check 6 table) = true :=
  by rfl

private theorem part2102_checked : part2102.every (check 6 table) = true :=
  by rfl

private theorem part2103_checked : part2103.every (check 6 table) = true :=
  node_checked part2101_checked (by rfl) part2102_checked

private theorem part2104_checked : part2104.every (check 6 table) = true :=
  by rfl

private theorem part2105_checked : part2105.every (check 6 table) = true :=
  by rfl

private theorem part2106_checked : part2106.every (check 6 table) = true :=
  node_checked part2104_checked (by rfl) part2105_checked

private theorem part2107_checked : part2107.every (check 6 table) = true :=
  node_checked part2103_checked (by rfl) part2106_checked

private theorem part2108_checked : part2108.every (check 6 table) = true :=
  node_checked part2100_checked (by rfl) part2107_checked

private theorem part2109_checked : part2109.every (check 6 table) = true :=
  node_checked part2093_checked (by rfl) part2108_checked

private theorem part2110_checked : part2110.every (check 6 table) = true :=
  node_checked part2078_checked (by rfl) part2109_checked

private theorem part2111_checked : part2111.every (check 6 table) = true :=
  by rfl

private theorem part2112_checked : part2112.every (check 6 table) = true :=
  by rfl

private theorem part2113_checked : part2113.every (check 6 table) = true :=
  node_checked part2111_checked (by rfl) part2112_checked

private theorem part2114_checked : part2114.every (check 6 table) = true :=
  by rfl

private theorem part2115_checked : part2115.every (check 6 table) = true :=
  by rfl

private theorem part2116_checked : part2116.every (check 6 table) = true :=
  node_checked part2114_checked (by rfl) part2115_checked

private theorem part2117_checked : part2117.every (check 6 table) = true :=
  node_checked part2113_checked (by rfl) part2116_checked

private theorem part2118_checked : part2118.every (check 6 table) = true :=
  by rfl

private theorem part2119_checked : part2119.every (check 6 table) = true :=
  by rfl

private theorem part2120_checked : part2120.every (check 6 table) = true :=
  node_checked part2118_checked (by rfl) part2119_checked

private theorem part2121_checked : part2121.every (check 6 table) = true :=
  by rfl

private theorem part2122_checked : part2122.every (check 6 table) = true :=
  by rfl

private theorem part2123_checked : part2123.every (check 6 table) = true :=
  node_checked part2121_checked (by rfl) part2122_checked

private theorem part2124_checked : part2124.every (check 6 table) = true :=
  node_checked part2120_checked (by rfl) part2123_checked

private theorem part2125_checked : part2125.every (check 6 table) = true :=
  node_checked part2117_checked (by rfl) part2124_checked

private theorem part2126_checked : part2126.every (check 6 table) = true :=
  by rfl

private theorem part2127_checked : part2127.every (check 6 table) = true :=
  by rfl

private theorem part2128_checked : part2128.every (check 6 table) = true :=
  node_checked part2126_checked (by rfl) part2127_checked

private theorem part2129_checked : part2129.every (check 6 table) = true :=
  by rfl

private theorem part2130_checked : part2130.every (check 6 table) = true :=
  by rfl

private theorem part2131_checked : part2131.every (check 6 table) = true :=
  node_checked part2129_checked (by rfl) part2130_checked

private theorem part2132_checked : part2132.every (check 6 table) = true :=
  node_checked part2128_checked (by rfl) part2131_checked

private theorem part2133_checked : part2133.every (check 6 table) = true :=
  by rfl

private theorem part2134_checked : part2134.every (check 6 table) = true :=
  by rfl

private theorem part2135_checked : part2135.every (check 6 table) = true :=
  node_checked part2133_checked (by rfl) part2134_checked

private theorem part2136_checked : part2136.every (check 6 table) = true :=
  by rfl

private theorem part2137_checked : part2137.every (check 6 table) = true :=
  by rfl

private theorem part2138_checked : part2138.every (check 6 table) = true :=
  node_checked part2136_checked (by rfl) part2137_checked

private theorem part2139_checked : part2139.every (check 6 table) = true :=
  node_checked part2135_checked (by rfl) part2138_checked

private theorem part2140_checked : part2140.every (check 6 table) = true :=
  node_checked part2132_checked (by rfl) part2139_checked

private theorem part2141_checked : part2141.every (check 6 table) = true :=
  node_checked part2125_checked (by rfl) part2140_checked

private theorem part2142_checked : part2142.every (check 6 table) = true :=
  by rfl

private theorem part2143_checked : part2143.every (check 6 table) = true :=
  by rfl

private theorem part2144_checked : part2144.every (check 6 table) = true :=
  node_checked part2142_checked (by rfl) part2143_checked

private theorem part2145_checked : part2145.every (check 6 table) = true :=
  by rfl

private theorem part2146_checked : part2146.every (check 6 table) = true :=
  by rfl

private theorem part2147_checked : part2147.every (check 6 table) = true :=
  node_checked part2145_checked (by rfl) part2146_checked

private theorem part2148_checked : part2148.every (check 6 table) = true :=
  node_checked part2144_checked (by rfl) part2147_checked

private theorem part2149_checked : part2149.every (check 6 table) = true :=
  by rfl

private theorem part2150_checked : part2150.every (check 6 table) = true :=
  by rfl

private theorem part2151_checked : part2151.every (check 6 table) = true :=
  node_checked part2149_checked (by rfl) part2150_checked

private theorem part2152_checked : part2152.every (check 6 table) = true :=
  by rfl

private theorem part2153_checked : part2153.every (check 6 table) = true :=
  by rfl

private theorem part2154_checked : part2154.every (check 6 table) = true :=
  node_checked part2152_checked (by rfl) part2153_checked

private theorem part2155_checked : part2155.every (check 6 table) = true :=
  node_checked part2151_checked (by rfl) part2154_checked

private theorem part2156_checked : part2156.every (check 6 table) = true :=
  node_checked part2148_checked (by rfl) part2155_checked

private theorem part2157_checked : part2157.every (check 6 table) = true :=
  by rfl

private theorem part2158_checked : part2158.every (check 6 table) = true :=
  by rfl

private theorem part2159_checked : part2159.every (check 6 table) = true :=
  node_checked part2157_checked (by rfl) part2158_checked

private theorem part2160_checked : part2160.every (check 6 table) = true :=
  by rfl

private theorem part2161_checked : part2161.every (check 6 table) = true :=
  by rfl

private theorem part2162_checked : part2162.every (check 6 table) = true :=
  node_checked part2160_checked (by rfl) part2161_checked

private theorem part2163_checked : part2163.every (check 6 table) = true :=
  node_checked part2159_checked (by rfl) part2162_checked

private theorem part2164_checked : part2164.every (check 6 table) = true :=
  by rfl

private theorem part2165_checked : part2165.every (check 6 table) = true :=
  by rfl

private theorem part2166_checked : part2166.every (check 6 table) = true :=
  node_checked part2164_checked (by rfl) part2165_checked

private theorem part2167_checked : part2167.every (check 6 table) = true :=
  by rfl

private theorem part2168_checked : part2168.every (check 6 table) = true :=
  by rfl

private theorem part2169_checked : part2169.every (check 6 table) = true :=
  node_checked part2167_checked (by rfl) part2168_checked

private theorem part2170_checked : part2170.every (check 6 table) = true :=
  node_checked part2166_checked (by rfl) part2169_checked

private theorem part2171_checked : part2171.every (check 6 table) = true :=
  node_checked part2163_checked (by rfl) part2170_checked

private theorem part2172_checked : part2172.every (check 6 table) = true :=
  node_checked part2156_checked (by rfl) part2171_checked

private theorem part2173_checked : part2173.every (check 6 table) = true :=
  node_checked part2141_checked (by rfl) part2172_checked

private theorem part2174_checked : part2174.every (check 6 table) = true :=
  node_checked part2110_checked (by rfl) part2173_checked

private theorem part2175_checked : part2175.every (check 6 table) = true :=
  by rfl

private theorem part2176_checked : part2176.every (check 6 table) = true :=
  by rfl

private theorem part2177_checked : part2177.every (check 6 table) = true :=
  node_checked part2175_checked (by rfl) part2176_checked

private theorem part2178_checked : part2178.every (check 6 table) = true :=
  by rfl

private theorem part2179_checked : part2179.every (check 6 table) = true :=
  by rfl

private theorem part2180_checked : part2180.every (check 6 table) = true :=
  node_checked part2178_checked (by rfl) part2179_checked

private theorem part2181_checked : part2181.every (check 6 table) = true :=
  node_checked part2177_checked (by rfl) part2180_checked

private theorem part2182_checked : part2182.every (check 6 table) = true :=
  by rfl

private theorem part2183_checked : part2183.every (check 6 table) = true :=
  by rfl

private theorem part2184_checked : part2184.every (check 6 table) = true :=
  node_checked part2182_checked (by rfl) part2183_checked

private theorem part2185_checked : part2185.every (check 6 table) = true :=
  by rfl

private theorem part2186_checked : part2186.every (check 6 table) = true :=
  by rfl

private theorem part2187_checked : part2187.every (check 6 table) = true :=
  node_checked part2185_checked (by rfl) part2186_checked

private theorem part2188_checked : part2188.every (check 6 table) = true :=
  node_checked part2184_checked (by rfl) part2187_checked

private theorem part2189_checked : part2189.every (check 6 table) = true :=
  node_checked part2181_checked (by rfl) part2188_checked

private theorem part2190_checked : part2190.every (check 6 table) = true :=
  by rfl

private theorem part2191_checked : part2191.every (check 6 table) = true :=
  by rfl

private theorem part2192_checked : part2192.every (check 6 table) = true :=
  node_checked part2190_checked (by rfl) part2191_checked

private theorem part2193_checked : part2193.every (check 6 table) = true :=
  by rfl

private theorem part2194_checked : part2194.every (check 6 table) = true :=
  by rfl

private theorem part2195_checked : part2195.every (check 6 table) = true :=
  node_checked part2193_checked (by rfl) part2194_checked

private theorem part2196_checked : part2196.every (check 6 table) = true :=
  node_checked part2192_checked (by rfl) part2195_checked

private theorem part2197_checked : part2197.every (check 6 table) = true :=
  by rfl

private theorem part2198_checked : part2198.every (check 6 table) = true :=
  by rfl

private theorem part2199_checked : part2199.every (check 6 table) = true :=
  node_checked part2197_checked (by rfl) part2198_checked

private theorem part2200_checked : part2200.every (check 6 table) = true :=
  by rfl

private theorem part2201_checked : part2201.every (check 6 table) = true :=
  by rfl

private theorem part2202_checked : part2202.every (check 6 table) = true :=
  node_checked part2200_checked (by rfl) part2201_checked

private theorem part2203_checked : part2203.every (check 6 table) = true :=
  node_checked part2199_checked (by rfl) part2202_checked

private theorem part2204_checked : part2204.every (check 6 table) = true :=
  node_checked part2196_checked (by rfl) part2203_checked

private theorem part2205_checked : part2205.every (check 6 table) = true :=
  node_checked part2189_checked (by rfl) part2204_checked

private theorem part2206_checked : part2206.every (check 6 table) = true :=
  by rfl

private theorem part2207_checked : part2207.every (check 6 table) = true :=
  by rfl

private theorem part2208_checked : part2208.every (check 6 table) = true :=
  node_checked part2206_checked (by rfl) part2207_checked

private theorem part2209_checked : part2209.every (check 6 table) = true :=
  by rfl

private theorem part2210_checked : part2210.every (check 6 table) = true :=
  by rfl

private theorem part2211_checked : part2211.every (check 6 table) = true :=
  node_checked part2209_checked (by rfl) part2210_checked

private theorem part2212_checked : part2212.every (check 6 table) = true :=
  node_checked part2208_checked (by rfl) part2211_checked

private theorem part2213_checked : part2213.every (check 6 table) = true :=
  by rfl

private theorem part2214_checked : part2214.every (check 6 table) = true :=
  by rfl

private theorem part2215_checked : part2215.every (check 6 table) = true :=
  node_checked part2213_checked (by rfl) part2214_checked

private theorem part2216_checked : part2216.every (check 6 table) = true :=
  by rfl

private theorem part2217_checked : part2217.every (check 6 table) = true :=
  by rfl

private theorem part2218_checked : part2218.every (check 6 table) = true :=
  node_checked part2216_checked (by rfl) part2217_checked

private theorem part2219_checked : part2219.every (check 6 table) = true :=
  node_checked part2215_checked (by rfl) part2218_checked

private theorem part2220_checked : part2220.every (check 6 table) = true :=
  node_checked part2212_checked (by rfl) part2219_checked

private theorem part2221_checked : part2221.every (check 6 table) = true :=
  by rfl

private theorem part2222_checked : part2222.every (check 6 table) = true :=
  by rfl

private theorem part2223_checked : part2223.every (check 6 table) = true :=
  node_checked part2221_checked (by rfl) part2222_checked

private theorem part2224_checked : part2224.every (check 6 table) = true :=
  by rfl

private theorem part2225_checked : part2225.every (check 6 table) = true :=
  by rfl

private theorem part2226_checked : part2226.every (check 6 table) = true :=
  node_checked part2224_checked (by rfl) part2225_checked

private theorem part2227_checked : part2227.every (check 6 table) = true :=
  node_checked part2223_checked (by rfl) part2226_checked

private theorem part2228_checked : part2228.every (check 6 table) = true :=
  by rfl

private theorem part2229_checked : part2229.every (check 6 table) = true :=
  by rfl

private theorem part2230_checked : part2230.every (check 6 table) = true :=
  node_checked part2228_checked (by rfl) part2229_checked

private theorem part2231_checked : part2231.every (check 6 table) = true :=
  by rfl

private theorem part2232_checked : part2232.every (check 6 table) = true :=
  by rfl

private theorem part2233_checked : part2233.every (check 6 table) = true :=
  node_checked part2231_checked (by rfl) part2232_checked

private theorem part2234_checked : part2234.every (check 6 table) = true :=
  node_checked part2230_checked (by rfl) part2233_checked

private theorem part2235_checked : part2235.every (check 6 table) = true :=
  node_checked part2227_checked (by rfl) part2234_checked

private theorem part2236_checked : part2236.every (check 6 table) = true :=
  node_checked part2220_checked (by rfl) part2235_checked

private theorem part2237_checked : part2237.every (check 6 table) = true :=
  node_checked part2205_checked (by rfl) part2236_checked

private theorem part2238_checked : part2238.every (check 6 table) = true :=
  by rfl

private theorem part2239_checked : part2239.every (check 6 table) = true :=
  by rfl

private theorem part2240_checked : part2240.every (check 6 table) = true :=
  node_checked part2238_checked (by rfl) part2239_checked

private theorem part2241_checked : part2241.every (check 6 table) = true :=
  by rfl

private theorem part2242_checked : part2242.every (check 6 table) = true :=
  by rfl

private theorem part2243_checked : part2243.every (check 6 table) = true :=
  node_checked part2241_checked (by rfl) part2242_checked

private theorem part2244_checked : part2244.every (check 6 table) = true :=
  node_checked part2240_checked (by rfl) part2243_checked

private theorem part2245_checked : part2245.every (check 6 table) = true :=
  by rfl

private theorem part2246_checked : part2246.every (check 6 table) = true :=
  by rfl

private theorem part2247_checked : part2247.every (check 6 table) = true :=
  node_checked part2245_checked (by rfl) part2246_checked

private theorem part2248_checked : part2248.every (check 6 table) = true :=
  by rfl

private theorem part2249_checked : part2249.every (check 6 table) = true :=
  by rfl

private theorem part2250_checked : part2250.every (check 6 table) = true :=
  node_checked part2248_checked (by rfl) part2249_checked

private theorem part2251_checked : part2251.every (check 6 table) = true :=
  node_checked part2247_checked (by rfl) part2250_checked

private theorem part2252_checked : part2252.every (check 6 table) = true :=
  node_checked part2244_checked (by rfl) part2251_checked

private theorem part2253_checked : part2253.every (check 6 table) = true :=
  by rfl

private theorem part2254_checked : part2254.every (check 6 table) = true :=
  by rfl

private theorem part2255_checked : part2255.every (check 6 table) = true :=
  node_checked part2253_checked (by rfl) part2254_checked

private theorem part2256_checked : part2256.every (check 6 table) = true :=
  by rfl

private theorem part2257_checked : part2257.every (check 6 table) = true :=
  by rfl

private theorem part2258_checked : part2258.every (check 6 table) = true :=
  node_checked part2256_checked (by rfl) part2257_checked

private theorem part2259_checked : part2259.every (check 6 table) = true :=
  node_checked part2255_checked (by rfl) part2258_checked

private theorem part2260_checked : part2260.every (check 6 table) = true :=
  by rfl

private theorem part2261_checked : part2261.every (check 6 table) = true :=
  by rfl

private theorem part2262_checked : part2262.every (check 6 table) = true :=
  node_checked part2260_checked (by rfl) part2261_checked

private theorem part2263_checked : part2263.every (check 6 table) = true :=
  by rfl

private theorem part2264_checked : part2264.every (check 6 table) = true :=
  by rfl

private theorem part2265_checked : part2265.every (check 6 table) = true :=
  node_checked part2263_checked (by rfl) part2264_checked

private theorem part2266_checked : part2266.every (check 6 table) = true :=
  node_checked part2262_checked (by rfl) part2265_checked

private theorem part2267_checked : part2267.every (check 6 table) = true :=
  node_checked part2259_checked (by rfl) part2266_checked

private theorem part2268_checked : part2268.every (check 6 table) = true :=
  node_checked part2252_checked (by rfl) part2267_checked

private theorem part2269_checked : part2269.every (check 6 table) = true :=
  by rfl

private theorem part2270_checked : part2270.every (check 6 table) = true :=
  by rfl

private theorem part2271_checked : part2271.every (check 6 table) = true :=
  node_checked part2269_checked (by rfl) part2270_checked

private theorem part2272_checked : part2272.every (check 6 table) = true :=
  by rfl

private theorem part2273_checked : part2273.every (check 6 table) = true :=
  by rfl

private theorem part2274_checked : part2274.every (check 6 table) = true :=
  node_checked part2272_checked (by rfl) part2273_checked

private theorem part2275_checked : part2275.every (check 6 table) = true :=
  node_checked part2271_checked (by rfl) part2274_checked

private theorem part2276_checked : part2276.every (check 6 table) = true :=
  by rfl

private theorem part2277_checked : part2277.every (check 6 table) = true :=
  by rfl

private theorem part2278_checked : part2278.every (check 6 table) = true :=
  node_checked part2276_checked (by rfl) part2277_checked

private theorem part2279_checked : part2279.every (check 6 table) = true :=
  by rfl

private theorem part2280_checked : part2280.every (check 6 table) = true :=
  by rfl

private theorem part2281_checked : part2281.every (check 6 table) = true :=
  node_checked part2279_checked (by rfl) part2280_checked

private theorem part2282_checked : part2282.every (check 6 table) = true :=
  node_checked part2278_checked (by rfl) part2281_checked

private theorem part2283_checked : part2283.every (check 6 table) = true :=
  node_checked part2275_checked (by rfl) part2282_checked

private theorem part2284_checked : part2284.every (check 6 table) = true :=
  by rfl

private theorem part2285_checked : part2285.every (check 6 table) = true :=
  by rfl

private theorem part2286_checked : part2286.every (check 6 table) = true :=
  node_checked part2284_checked (by rfl) part2285_checked

private theorem part2287_checked : part2287.every (check 6 table) = true :=
  by rfl

private theorem part2288_checked : part2288.every (check 6 table) = true :=
  by rfl

private theorem part2289_checked : part2289.every (check 6 table) = true :=
  node_checked part2287_checked (by rfl) part2288_checked

private theorem part2290_checked : part2290.every (check 6 table) = true :=
  node_checked part2286_checked (by rfl) part2289_checked

private theorem part2291_checked : part2291.every (check 6 table) = true :=
  by rfl

private theorem part2292_checked : part2292.every (check 6 table) = true :=
  by rfl

private theorem part2293_checked : part2293.every (check 6 table) = true :=
  node_checked part2291_checked (by rfl) part2292_checked

private theorem part2294_checked : part2294.every (check 6 table) = true :=
  by rfl

private theorem part2295_checked : part2295.every (check 6 table) = true :=
  by rfl

private theorem part2296_checked : part2296.every (check 6 table) = true :=
  node_checked part2294_checked (by rfl) part2295_checked

private theorem part2297_checked : part2297.every (check 6 table) = true :=
  node_checked part2293_checked (by rfl) part2296_checked

private theorem part2298_checked : part2298.every (check 6 table) = true :=
  node_checked part2290_checked (by rfl) part2297_checked

private theorem part2299_checked : part2299.every (check 6 table) = true :=
  node_checked part2283_checked (by rfl) part2298_checked

private theorem part2300_checked : part2300.every (check 6 table) = true :=
  node_checked part2268_checked (by rfl) part2299_checked

private theorem part2301_checked : part2301.every (check 6 table) = true :=
  node_checked part2237_checked (by rfl) part2300_checked

theorem part2302_checked : part2302.every (check 6 table) = true :=
  node_checked part2174_checked (by rfl) part2301_checked

end ZeroSplit.BaseSix
