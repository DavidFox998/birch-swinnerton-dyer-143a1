# Banked trees — MANIFEST (T-MEP banking run, 2026-12-30)

Issued under David Fox's T-MEP order of 2026-12-30 (bank trees as
files + custody rule). The fleet trees died with their boxes on
2026-12-30 with only their gate reports collected. These trees were
re-emitted from the pinned machinery (repo head d791c8e2, branch
steward-count-bsd) and hash-verified against the gate reports that
gated them on the fleet. Custody: this repo (StewardGen/banked-trees/),
Google Drive (programme folder 1-vIWO0UIuhTJUPq6tUurlayaWl0T0xNb),
and the gate bench. The custody rule installed with this manifest:
no box is destroyed until its trees and reports are retrieved,
hash-verified, and confirmed in durable custody. No exceptions.

Hash verification: **21/21 MATCH, zero mismatches.** Each tree's
EMISSION.txt tree hash equals the hash recorded in its gate report.
Fresh-build spot gates (gate_runner, partial scope: smallest and
largest prime modules, plus RankBlock on layered trees; trio census
on the built scope): **21/21 PASS, findings 0, outside-trio 0,
sorryAx 0.** (143a1 CD required a corrected invocation: the runner
must be the clone's own copy so its rank-source read resolves the
pin ref; the first two attempts' findings were that environment
fault, named here, and the corrected run passes clean.)

| curve | layer | files | bytes | tree hash (sha256) | zip sha256 | Drive id |
|---|---|---|---|---|---|---|
| 143a1 | A | 1313 | 1190804 | ad4185bcceb584503e8ba6e0b37289d2b8798bbf58df01de4dedf1c7f36784df | d154805b165c26104210923181cf00b303fd97a30255bcb8b3b0ce116a17aa0f | 1PQjednz_HoLpMy2lXaJ5v6eJN5O4ZURo |
| 143a1 | B | 1314 | 908440 | ee7e783d4140ab5b29c7f590cf845e0585b5b965cf0161d787c674b696e93284 | 96146e02124dd21fc3c1b6d6e147dc0a294b9ea8d4431720d8de49deb561e963 | 1w5crD7fOZOhQN81lDvtmoe36ElmUQe_9 |
| 143a1 | CD | 1316 | 919706 | e6c6226590a3d24de0063a2b9e577d0cb5606366947420e0507a4ef9d09399c7 | fd85b8e097119cdbebdacbbe48b344a373a0aa6024034262322b4f063f3e5c57 | 1jxrOyj9_4ZsJ5PnwkdUxiuvEmLRPqIKK |
| 11a1 | A | 1313 | 1185459 | 3af155acdf7f710b408ec3ba015ccb2c75726d43ff0b95de63331aafd8bad364 | a00035e43340f7bb80c754178e5e64e4c1a5ae08e53261d9f0d8be8261504e67 | 18mQd6PX1kDigOaoexZRr2pbYKLaCha4x |
| 11a1 | B | 1314 | 901537 | 2d00d6b7a3138c7db0881f9f08d15ab582aceb4e6308217bc2f64b46739d140d | d7cbd409a4caeae9573764c9d72c2ac6d4e761493d73cbc17b9e6cc0051728e6 | 1yxIb6UZQTi0OlQzl343lgStTKKee17fj |
| 11a1 | CD | 1316 | 908539 | a86ab798cfa480b7b5f63c48f1c435a6d74fd88bf19af42b05a4e1e1c124cd0f | 505412b86578e211ef73820039a3bea08cbdca73139fa1dd05411d02869b0732 | 1-a_pma6lx8nc9j1XaRYAc7yizR5Xmmzi |
| 37a1 | A | 1312 | 1184373 | f8df1cd0d6d46a6f84992c2ea0c938569a151f139646c4dae44adb038543dd3e | c4d9f53932ee65cda5137cda7d34c5634be7e4829073c1ae6573dfc3d5868d86 | 1fCkC4tv3ukaE9Eriro4L8ClKs4VEhaT7 |
| 37a1 | B | 1313 | 900894 | cebdf2630c164f9c4214cf127efb29e96c9930c32390ab43aceab9fe165df142 | b3bb441b679e20e2c34a27156e8d919323c83654b17fb5bc6afd2b925ff95485 | 1DKQwGYCeIbO51XE9aTqRkCRMSpxko5MQ |
| 37a1 | CD | 1315 | 907913 | 39474bbd1ed4b716c63bfc8d67b91beb97677ae8dfc386c68513f7f581093be6 | 977339e58d299e4e218da0f0b095d2eb7496322a289225d83c321b019a5b8628 | 1K9c5r3062Z85hEXgjTfwyuvJqGdzquaN |
| 389a1 | A | 1312 | 1191193 | ceda9e7104da6572c8f4ec42685778f6ee622e38f322dec0c9334fd046b00803 | ef6ac741ef189d76124829bfc25a889b29ada8f1db56f8c7c80c6d04874671ee | 17tDeSAcC3LVtYUKOiU3jNtF9gVI4PDvG |
| 389a1 | B | 1313 | 907499 | bfade59fa0145cf171a1d373324cec8824a7a94eead22344b9f590b61e02c2fc | f2c136bf9a76d9903f7351a8fa67887b4de98001123aa599baa5467eb853fbd0 | 1nF6F2ox0p2jDznXg5t9_0NywRpOxGGMz |
| 389a1 | CD | 1315 | 914421 | 505bc825401eba1cf969cdcc15da84a2802e8aad82fd3269cca0db487752f3f2 | 9f9d1acee67ee793d7e1e99bb1ad7750ffefc48f3854a11bd450043957151306 | 1dfc-dI4fur6klIT_TIHqfZ8QknkgGYjD |
| 27a1 | A | 1313 | 1185323 | 0513565a8316593bd5af5751dd02b3ce0804a5b4d47c54814d9e4070b364b2ad | af42d037541ce6ae2821a0b2325446606b4fa85f454facbc2980092c022debfb | 1ACPJWovCJqhNLa6fCELy8WX7vC7Od9vX |
| 27a1 | B | 1314 | 899049 | 147f0e595e5d4c9303b4310f2177fe123b0d6d3b7cff30b1adc197bf7678a9e0 | a9c303ff5376e98dd683016a78796c2d0d9b8a0959b1cddfe3e65092fd3e5e14 | 1XSViLXeXZE3uh7vOGxxXEndDLdik77e5 |
| 27a1 | CD | 1316 | 906117 | 7b1d83a8df24ea87d3a335b9228abdb663d22d480c0a549402a7206670300fb2 | 35fbf395390cfeef0113e5170db761724d4cda8bfc884ea31bd9b5a0586685f4 | 1MBX7kOVgh5txycZbMmLRpXQhUJ6JRABK |
| 32a1 | A | 1313 | 1185248 | 1b02277b453eead11914ee1de901e846fead73b878043691d235a43fc7caa33d | ed36d8c59095def46a2fe2fc5d640a287428a99ba3252224f54994f05246a77e | 1HejBw81LnKnk8EdQrnfWBrzMe1y-Dr3p |
| 32a1 | B | 1314 | 898964 | 359dbab4b70ebea567ca61ee4c2426b53b02e3f3afe93da3fec48954e09e82b5 | 3356c9d96a1c2852154bd19367d2c74904f9e2046304c25282f9afa5e07b580c | 1AiuNFdhC2T6WMTQl5BV4U_-lk7XhiNRL |
| 32a1 | CD | 1316 | 906032 | 954d2b5a50323be62a3b0529e7feb4d3dd133e9739e0cc920c5f198ea1f500ae | 130d52ad2e15e0aa90c5d79b70306440354f3b059d38276c2aa8c70fed1f8689 | 1PbfetPBvjWXBXqtG_tRRT8It4Q-V5YLt |
| 36a1 | A | 1313 | 1185241 | 44aa5f428a1682c02b6dfcca128cd80183a6f9d407f4e7ff26e9578ec1fb9d26 | 912b2ea514c0f21394a80d73876fb7302e796304322270391cd8556041cfc27f | 1TNsD8iJ96UGtsnyXM7lke9BFNlCez9eI |
| 36a1 | B | 1314 | 899450 | eeb461809334bbab1e5c794388030d0d26caa7c6e89d437cebe721883f70ae56 | 7b99b0f1c3bafc490d50d8fb20766a3a96de8fc40908c640d48767e7f655ab95 | 10IUW8K3NTWgF2zwT15iD34n56_3xcBqT |
| 36a1 | CD | 1316 | 906518 | d3558307f486df12cb76f24f6217774fdb7d44ef2e048feca7ebbaa316eb121c | 7e029506332b3f38adf32239202d43a57220d4f48c1d68659d965ab3c04f21c0 | 1Jnl3QE2Bpq62YR_S49ZR8fQtbFLBoaTC |

Totals: 21 trees, 27595 files, 20992720 bytes of Lean source.
Gate reports of record: Brick A — gate-fleet/<curve>/; Brick B
(post-Phase-0) — gate-fleetB2/<curve>/; Bricks C/D — gate-fleetCD/.
Spot reports: spot-reports/ on the gate bench, 2026-12-30.
