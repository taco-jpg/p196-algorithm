#!/usr/bin/env python3
"""Copy-only534 accepted pairs: exact296 delegate, fourteen original leaf groups, three new lookup pilot targets."""
from pathlib import Path, PurePosixPath
import base64, copy, gzip, hashlib, io, json, os, re, runpy

CONTEXT_SHA = 'a86be87ce4f933fd03a59b0cdeb08a179da527da2f6b4873b33a99eecd6fefdf'
BASE296_SHA = '14418efb69d99bc6106084e340b5197e731ec0c61f70b642f0ed1d817772704d'
BASE_HELPER_SHA = '45db838e041c657ffeebd05882e863e44f93dcf6be6b5ebdf233654e813eccaa'
PUBLISHER_SHA = 'dc6a3e64ca95e12ddff476151d62ee91338085d60772de9459193670a06831a3'
OBJECT_LIMIT = 32 * 1024**2
LAST = 'P196.UniformSixRelaxationProbe.EvenEightSixteenLastInlet'
BINARY = 'P196.UniformSixRelaxationProbe.FiniteBinaryMaskProjection'
ADDED_ORDER = [
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2176",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2177",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2178",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2179",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2180",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2181",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2182",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2183",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2184",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2185",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2186",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2187",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2188",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2189",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2190",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2191",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Leaf136",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2192",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2193",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2194",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2195",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2196",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2197",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2198",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2199",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2200",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2201",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2202",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2203",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2204",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2205",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2206",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2207",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Leaf137",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2208",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2209",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2210",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2211",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2212",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2213",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2214",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2215",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2216",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2217",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2218",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2219",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2220",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2221",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2222",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2223",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Leaf138",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2224",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2225",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2226",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2227",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2228",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2229",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2230",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2231",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2232",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2233",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2234",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2235",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2236",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2237",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2238",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2239",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Leaf139",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2240",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2241",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2242",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2243",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2244",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2245",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2246",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2247",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2248",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2249",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2250",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2251",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2252",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2253",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2254",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2255",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Leaf140",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2256",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2257",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2258",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2259",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2260",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2261",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2262",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2263",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2264",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2265",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2266",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2267",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2268",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2269",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2270",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2271",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Leaf141",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2272",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2273",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2274",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2275",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2276",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2277",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2278",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2279",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2280",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2281",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2282",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2283",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2284",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2285",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2286",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2287",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Leaf142",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2288",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2289",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2290",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2291",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2292",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2293",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2294",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2295",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2296",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2297",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2298",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2299",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2300",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2301",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2302",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2303",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Leaf143",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2304",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2305",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2306",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2307",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2308",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2309",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2310",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2311",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2312",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2313",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2314",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2315",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2316",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2317",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2318",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2319",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Leaf144",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2320",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2321",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2322",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2323",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2324",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2325",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2326",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2327",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2328",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2329",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2330",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2331",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2332",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2333",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2334",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2335",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Leaf145",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2336",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2337",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2338",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2339",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2340",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2341",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2342",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2343",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2344",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2345",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2346",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2347",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2348",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2349",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2350",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2351",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Leaf146",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2352",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2353",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2354",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2355",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2356",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2357",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2358",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2359",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2360",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2361",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2362",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2363",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2364",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2365",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2366",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2367",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Leaf147",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2368",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2369",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2370",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2371",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2372",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2373",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2374",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2375",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2376",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2377",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2378",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2379",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2380",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2381",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2382",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2383",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Leaf148",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2384",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2385",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2386",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2387",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2388",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2389",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2390",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2391",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2392",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2393",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2394",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2395",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2396",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2397",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2398",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2399",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Leaf149"
]
ADDED = set(ADDED_ORDER)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def safe(name):
    p = PurePosixPath(name)
    assert name and '\\' not in name and not p.is_absolute() and '..' not in p.parts
    assert p.as_posix() == name
    return p

def restore(c, repo, out, download, sha):
    watched = {}
    def public(pin):
        path = repo.joinpath(*safe(pin['path']).parts)
        assert c['public_files'][pin['path']] == {'sha256': pin['sha256'], 'bytes': pin['bytes']}
        assert path.is_file() and not path.is_symlink()
        data = path.read_bytes()
        assert 0 <= len(data) <= OBJECT_LIMIT
        assert len(data) == pin['bytes'] and digest(data) == pin['sha256']
        watched[path] = (pin['sha256'], pin['bytes'])
        return data
    def put(root, name, data):
        path = root.joinpath(*safe(name).parts)
        path.parent.mkdir(parents=True, exist_ok=True)
        assert not path.exists() and not path.is_symlink()
        with path.open('xb') as stream:
            stream.write(data)
        path.chmod(0o444)
        return path
    def hardlink(src, root, name):
        path = root.joinpath(*safe(name).parts)
        path.parent.mkdir(parents=True, exist_ok=True)
        assert not path.exists() and not path.is_symlink()
        os.link(src, path)
        return path
    def pair_tuple(row):
        return (row['source_sha256'], row['object_sha256'], row['imports'])

    context_raw = public(c['accepted_context'])
    base296_raw = public(c['base296_context'])
    assert digest(context_raw) == CONTEXT_SHA
    assert digest(base296_raw) == BASE296_SHA
    ctx, base296 = json.loads(context_raw), json.loads(base296_raw)
    assert ctx['modules'] == c['modules'] and len(ctx['modules']) == 534
    assert len(ctx['files']) == 1248
    assert len(base296['modules']) == 296 and len(base296['files']) == 772
    assert set(ctx['modules']) == set(base296['modules']) | ADDED
    for module, row in base296['modules'].items():
        assert ctx['modules'][module] == row
    for name, pin in base296['files'].items():
        assert ctx['files'][name] == pin
    assert ctx['runtime'] == base296['runtime']
    assert ctx['runtime']['compiler_sha256'] == c['expected_compiler_sha256']
    assert ctx['runtime']['checker_sha256'] == c['expected_checker_sha256']
    assert ctx['runtime']['checker_commit'] == c['checker_source_commit']
    expected_accepted = dict(base296['files'])
    for module in ADDED_ORDER:
        row = ctx['modules'][module]
        assert row['new_compilation'] is False
        for kind in ('source', 'object'):
            assert row[kind] not in expected_accepted
            pin = ctx['files'][row[kind]]
            assert pin == {'sha256': row[kind + '_sha256'], 'bytes': row[kind + '_bytes']}
            expected_accepted[row[kind]] = pin
    assert expected_accepted == ctx['files']

    # Delegate the exact original Leaf136 caller, without any metadata rewrite.
    # Its seventeen accepted source slots are copied before their objects below.
    assert c['target_order'] == ["P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingRow2960","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeed2956"]
    assert set(c['targets']) == set(c['target_order'])
    assert not set(c['targets']) & set(ctx['modules'])
    copy_plan = json.loads(public(c['copy_plan']))
    assert copy_plan['accepted_context']['sha256'] == CONTEXT_SHA
    assert copy_plan['base_context']['sha256'] == BASE296_SHA
    assert copy_plan['added_order'] == ADDED_ORDER
    groups = copy_plan['groups']
    assert len(groups) == 14
    for leaf, entry in zip(range(136, 150), groups):
        assert entry['leaf'] == leaf
        group = entry['group']
        assert json.loads(public(entry['group_pin'])) == group
        expected = ['P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row' + str(i)
                    for i in range(16 * leaf, 16 * leaf + 16)]
        expected.append('P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Leaf' + str(leaf))
        assert group['modules'] == expected
        assert group['original_dependency_count'] == 296
        assert group['original_master_status'] == 'passed'
    original_caller_raw = public(c['base296_original_caller'])
    assert c['base296_original_caller'] == copy_plan['base296_caller']
    old_plan = json.loads(original_caller_raw)
    assert old_plan['accepted_context'] == c['base296_context']
    assert old_plan['modules'] == base296['modules']
    assert old_plan['restoration_helper'] == c['base296_restoration_helper'] == copy_plan['base296_helper']
    assert old_plan['verified_dependency_count'] == 296
    assert old_plan['target_order'] == groups[0]['group']['modules']
    assert len(old_plan['target_order']) == len(old_plan['targets']) == 17
    for module in old_plan['target_order']:
        assert old_plan['targets'][module]['source_sha256'] == ctx['modules'][module]['source_sha256']
        assert old_plan['targets'][module]['imports'] == ctx['modules'][module]['imports']
    for name, pin in old_plan['public_files'].items():
        assert c['public_files'][name] == pin
    old_helper_raw = public(c['base296_restoration_helper'])
    assert digest(old_helper_raw) == BASE_HELPER_SHA
    original = runpy.run_path(str(repo / c['base296_restoration_helper']['path']),
                              run_name='unchanged_accepted296_original_leaf136_source_staging')
    payload, archive_path, recovery296, base_unchanged = original['restore'](
        old_plan, repo, out, download, sha)
    assert recovery296['status'] == 'EXACT_296_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS'
    base_recovery = recovery296['base279_recovery']['base278_recovery']['base261_recovery']['base248_recovery']['base246_recovery']['base245_recovery']['base241_recovery']['base188_recovery']['base148_recovery']
    publisher_raw = public(c['publication_helper'])
    assert digest(publisher_raw) == PUBLISHER_SHA
    publisher = runpy.run_path(str(repo / c['publication_helper']['path']),
                              run_name='unchanged_accepted_target_validator')
    recovered, original_contexts, seen_groups = {}, [], set()
    assert len(c['accepted_after241_groups']) == 1
    for entry in groups:
        group = entry['group']
        label = group['label']
        assert label not in seen_groups
        seen_groups.add(label)
        root = Path(group['original_output'])
        assert root.is_absolute() and root.parent == Path(os.environ['RUNNER_TEMP']).resolve()
        assert str(root).startswith('/home/runner/work/_temp/d13-')
        assert root not in {out, Path(base_recovery['original_paths_preserved_under'])}
        assert not root.exists() and not root.is_symlink()
        root.mkdir()
        raw_records = {}
        for member, pin in group['records'].items():
            data = public(pin)
            raw_records[member] = data
            put(root, member, data)
        master = json.loads(raw_records['strict-object-verification.json'])
        pins = json.loads(raw_records['source_pins.json'])
        for pin in group.get('evidence', []): public(pin)
        receipt_manifest = json.loads(raw_records['receipt_manifest.json'])
        assert receipt_manifest['status'] == master['status']
        assert receipt_manifest['source_commit'] == master['source_commit']
        assert receipt_manifest['completed_targets'] == master['completed_targets']
        for member, expected in receipt_manifest['sha256'].items():
            assert member in raw_records and digest(raw_records[member]) == expected
        assert digest(raw_records['strict-object-verification.json']) == group['master_sha256']
        assert digest(raw_records['source_pins.json']) == master['manifest_sha256']
        assert master['status'] == group['original_master_status']
        assert master['completed_targets'] == group['modules']
        assert pins['target_order'] == group['modules']
        assert master['source_commit'] == group['original_source_commit']
        assert master['modules'] == pins['modules']
        assert len(master['modules']) == group['original_dependency_count']
        assert master['compiler_sha256'] == c['expected_compiler_sha256']
        assert master['checker_sha256'] == c['expected_checker_sha256']
        assert master['checker_commit'] == c['checker_source_commit']
        assert master.get('LEAN_NUM_THREADS') == '1'
        for module, old in master['modules'].items():
            assert module in ctx['modules']
            assert pair_tuple(old) == pair_tuple(ctx['modules'][module])
        originals = publisher['Inputs'](root)
        assert originals.document('strict-object-verification.json', group['master_sha256']) == master
        assert originals.document('source_pins.json', master['manifest_sha256']) == pins
        assert group['modules'] and set(group['modules']) <= ADDED
        for module in group['modules']:
            assert module not in recovered
            row = ctx['modules'][module]
            actual = master['targets'][module]
            binding = pins['targets'][module]
            spec = group['pairs'][module]
            index = pins['target_order'].index(module)
            assert actual['status'] == 'passed' and actual['stage'] == 'complete'
            assert json.loads(raw_records['target-' + str(index) + '.json']) == actual
            assert row['provenance']['master_sha256'] == group['master_sha256']
            assert row['provenance']['target_sha256'] == digest(raw_records['target-' + str(index) + '.json'])
            assert row['provenance']['source_commit'] == group['original_source_commit']
            assert row['provenance']['receipt_commit'] == group['original_receipt_commit']
            assert row['provenance']['selector'] == ['targets', module]
            assert actual['source_sha256'] == binding['source_sha256'] == row['source_sha256']
            assert actual['object_sha256'] == row['object_sha256']
            assert binding['source'] == row['source'] and binding['object'] == row['object']
            assert binding['imports'] == row['imports']
            assert spec['object_sha256'] == row['object_sha256']
            assert spec['object_bytes'] == row['object_bytes']
            source = public(spec['source'])
            assert digest(source) == row['source_sha256'] and len(source) == row['source_bytes']
            assert re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$', source.decode(), re.M) == row['imports']
            encoded = public(spec['encoded_object'])
            compressed = base64.b64decode(b''.join(encoded.split()), validate=True)
            if spec.get('gzip_sha256') is not None:
                assert digest(compressed) == spec['gzip_sha256']
                assert len(compressed) == spec['gzip_bytes']
            with gzip.GzipFile(fileobj=io.BytesIO(compressed), mode='rb') as stream:
                obj = stream.read(OBJECT_LIMIT + 1)
            assert 0 < len(obj) <= OBJECT_LIMIT
            assert len(obj) == row['object_bytes'] and digest(obj) == row['object_sha256']
            src = payload / row['source']
            if src.exists():
                assert module in ADDED  # exact original accepted source identity
                assert src.is_file() and not src.is_symlink()
                assert src.read_bytes() == source
            else:
                put(payload, row['source'], source)
            object_path = put(payload, row['object'], obj)
            hardlink(src, root, 'payload/' + row['source'])
            hardlink(object_path, root, 'payload/' + row['object'])
            assert actual['source'] == str(root / 'payload' / row['source'])
            assert actual['object'] == str(root / 'payload' / row['object'])
            for key, prefix in [('build', 'strict-build-'), ('replay', 'official-same-object-replay-'),
                                ('endpoint_audit', 'audit-imported-endpoints-')]:
                action = actual[key]
                assert json.loads(raw_records[prefix + str(index) + '.json']) == action
                assert action in master['actions']
                assert action['exit_code'] == 0 and action['status'] == 'passed'
                assert action['wall_timeout'] is False
                assert action['cpu_limit_seconds'] == 1200 and action['wall_limit_seconds'] == 1210
                assert action['address_space_limit_bytes'] == 8 * 1024**3
                assert action['LEAN_NUM_THREADS'] == '1' and len(action['cpu_affinity']) == 1
                assert action['cwd'] == str(root / 'payload/sources')
                assert action['LEAN_PATH'] == str(root / 'payload/lib')
                assert action['log'] == str(root / (prefix + str(index) + '.log'))
                if key == 'build':
                    expected = [master['compiler'], '-j1', '-DwarningAsError=true',
                                '-o', actual['object'], actual['source']]
                elif key == 'replay':
                    expected = [master['checker'], module]
                else:
                    expected = [master['compiler'], '-j1', '-DwarningAsError=true',
                                str(root / ('AuditTarget' + str(index) + '.lean'))]
                assert action['command'] == expected
            checked = publisher['new_target'](originals, pins, master, module)
            assert checked is not None
            assert checked['axioms'] == actual['axioms'] == row['provenance']['axioms']
            assert checked['selector'] == ['targets', module]
            recovered[module] = {
                'source_sha256': row['source_sha256'], 'object_sha256': row['object_sha256'],
                'object_bytes': row['object_bytes'], 'master_sha256': group['master_sha256'],
                'target_sha256': row['provenance']['target_sha256'],
                'original_master_status': master['status'], 'original_output': str(root),
                'selected_raw_target_and_actions_unchanged': True,
                'source_object_same_as_original_accepted_bytes': True,
                'old_compiler_calls': 0, 'old_replay_calls': 0,
            }
        originals.unchanged()
        original_contexts.append(originals)
    assert set(recovered) == ADDED
    # Stage only the three new lookup pilot sources after all original copies.
    for module in c['target_order']:
        row = c['targets'][module]
        source = public({'path': row['public_source_path'], 'sha256': row['source_sha256'], 'bytes': row['source_bytes']})
        assert re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$', source.decode(), re.M) == row['imports']
        put(payload, row['source'], source)
    expected_files = dict(ctx['files'])
    for module in c['target_order']:
        row = c['targets'][module]
        assert row['source'] not in expected_files
        expected_files[row['source']] = {'sha256': row['source_sha256'], 'bytes': row['source_bytes']}
    assert expected_files == c['files'] and len(expected_files) == 1251
    for name, pin in expected_files.items():
        path = payload / name
        assert path.is_file() and not path.is_symlink()
        assert pin.get('bytes') is None or path.stat().st_size == pin['bytes']
        assert sha(path) == pin['sha256']
    expected_objects = {row['object'] for row in ctx['modules'].values()}
    actual_objects = {path.relative_to(payload).as_posix()
                      for path in (payload / 'lib').rglob('*.olean')}
    assert expected_objects == actual_objects
    def unchanged():
        base_unchanged()
        for original_input in original_contexts:
            original_input.unchanged()
        for path, (expected, size) in watched.items():
            assert path.is_file() and not path.is_symlink()
            assert path.stat().st_size == size and sha(path) == expected
        for module in ADDED:
            row = ctx['modules'][module]
            assert sha(payload / row['source']) == row['source_sha256']
            assert sha(payload / row['object']) == row['object_sha256']
    unchanged()
    recovery = {
        'status': 'EXACT_534_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS',
        'base296_recovery': recovery296,
        'accepted_context_sha256': digest(context_raw),
        'base296_context_sha256': digest(base296_raw),
        'copied_original_pairs': 296, 'copied_additional_accepted_pairs': recovered,
        'old_module_records_preserved': True, 'original_receipts_not_rebound': True,
        'dependency_compilations': 0, 'dependency_replays': 0,
        'historical_native_attempts_preserved': c['interrupted_native_attempts'],
    }
    (out / 'accepted534-recovery.json').write_text(json.dumps(recovery, indent=2) + '\n')
    return payload, archive_path, recovery, unchanged
