import P196.X07AdaptiveZeros.CoupledRegularR304.Data

/-! Complete canonical digits for the saved r304 point; actual reachability is supplied separately. -/
namespace X07AdaptiveZeros.CoupledRegularR304
open DecimalDigits
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def sourceDigits (i : Nat) : Nat :=
  if i<821 then
    if i < 410 then
      if i < 205 then
        if i < 102 then
          if i < 51 then
            if i < 25 then
              if i < 12 then
                if i < 6 then
                  if i < 3 then
                    if i < 1 then
                      7
                    else
                      if i < 2 then
                        9
                      else
                        5
                  else
                    if i < 4 then
                      9
                    else
                      if i < 5 then
                        9
                      else
                        5
                else
                  if i < 9 then
                    if i < 7 then
                      2
                    else
                      if i < 8 then
                        2
                      else
                        3
                  else
                    if i < 10 then
                      6
                    else
                      if i < 11 then
                        1
                      else
                        2
              else
                if i < 18 then
                  if i < 15 then
                    if i < 13 then
                      0
                    else
                      if i < 14 then
                        2
                      else
                        6
                  else
                    if i < 16 then
                      8
                    else
                      if i < 17 then
                        8
                      else
                        3
                else
                  if i < 21 then
                    if i < 19 then
                      7
                    else
                      if i < 20 then
                        4
                      else
                        4
                  else
                    if i < 23 then
                      if i < 22 then
                        6
                      else
                        2
                    else
                      if i < 24 then
                        1
                      else
                        4
            else
              if i < 38 then
                if i < 31 then
                  if i < 28 then
                    if i < 26 then
                      4
                    else
                      if i < 27 then
                        0
                      else
                        2
                  else
                    if i < 29 then
                      8
                    else
                      if i < 30 then
                        4
                      else
                        2
                else
                  if i < 34 then
                    if i < 32 then
                      6
                    else
                      if i < 33 then
                        1
                      else
                        8
                  else
                    if i < 36 then
                      if i < 35 then
                        7
                      else
                        5
                    else
                      if i < 37 then
                        9
                      else
                        2
              else
                if i < 44 then
                  if i < 41 then
                    if i < 39 then
                      8
                    else
                      if i < 40 then
                        1
                      else
                        4
                  else
                    if i < 42 then
                      2
                    else
                      if i < 43 then
                        0
                      else
                        3
                else
                  if i < 47 then
                    if i < 45 then
                      3
                    else
                      if i < 46 then
                        5
                      else
                        2
                  else
                    if i < 49 then
                      if i < 48 then
                        5
                      else
                        4
                    else
                      if i < 50 then
                        0
                      else
                        4
          else
            if i < 76 then
              if i < 63 then
                if i < 57 then
                  if i < 54 then
                    if i < 52 then
                      2
                    else
                      if i < 53 then
                        6
                      else
                        0
                  else
                    if i < 55 then
                      6
                    else
                      if i < 56 then
                        7
                      else
                        8
                else
                  if i < 60 then
                    if i < 58 then
                      1
                    else
                      if i < 59 then
                        7
                      else
                        8
                  else
                    if i < 61 then
                      3
                    else
                      if i < 62 then
                        5
                      else
                        1
              else
                if i < 69 then
                  if i < 66 then
                    if i < 64 then
                      4
                    else
                      if i < 65 then
                        3
                      else
                        3
                  else
                    if i < 67 then
                      0
                    else
                      if i < 68 then
                        0
                      else
                        0
                else
                  if i < 72 then
                    if i < 70 then
                      2
                    else
                      if i < 71 then
                        0
                      else
                        2
                  else
                    if i < 74 then
                      if i < 73 then
                        1
                      else
                        6
                    else
                      if i < 75 then
                        2
                      else
                        7
            else
              if i < 89 then
                if i < 82 then
                  if i < 79 then
                    if i < 77 then
                      4
                    else
                      if i < 78 then
                        7
                      else
                        9
                  else
                    if i < 80 then
                      6
                    else
                      if i < 81 then
                        8
                      else
                        8
                else
                  if i < 85 then
                    if i < 83 then
                      0
                    else
                      if i < 84 then
                        8
                      else
                        6
                  else
                    if i < 87 then
                      if i < 86 then
                        1
                      else
                        0
                    else
                      if i < 88 then
                        3
                      else
                        4
              else
                if i < 95 then
                  if i < 92 then
                    if i < 90 then
                      2
                    else
                      if i < 91 then
                        0
                      else
                        6
                  else
                    if i < 93 then
                      3
                    else
                      if i < 94 then
                        1
                      else
                        2
                else
                  if i < 98 then
                    if i < 96 then
                      8
                    else
                      if i < 97 then
                        5
                      else
                        2
                  else
                    if i < 100 then
                      if i < 99 then
                        0
                      else
                        9
                    else
                      if i < 101 then
                        5
                      else
                        3
        else
          if i < 153 then
            if i < 127 then
              if i < 114 then
                if i < 108 then
                  if i < 105 then
                    if i < 103 then
                      5
                    else
                      if i < 104 then
                        5
                      else
                        6
                  else
                    if i < 106 then
                      4
                    else
                      if i < 107 then
                        6
                      else
                        2
                else
                  if i < 111 then
                    if i < 109 then
                      0
                    else
                      if i < 110 then
                        9
                      else
                        2
                  else
                    if i < 112 then
                      9
                    else
                      if i < 113 then
                        0
                      else
                        6
              else
                if i < 120 then
                  if i < 117 then
                    if i < 115 then
                      3
                    else
                      if i < 116 then
                        9
                      else
                        3
                  else
                    if i < 118 then
                      7
                    else
                      if i < 119 then
                        9
                      else
                        8
                else
                  if i < 123 then
                    if i < 121 then
                      2
                    else
                      if i < 122 then
                        3
                      else
                        3
                  else
                    if i < 125 then
                      if i < 124 then
                        6
                      else
                        3
                    else
                      if i < 126 then
                        2
                      else
                        0
            else
              if i < 140 then
                if i < 133 then
                  if i < 130 then
                    if i < 128 then
                      7
                    else
                      if i < 129 then
                        7
                      else
                        3
                  else
                    if i < 131 then
                      9
                    else
                      if i < 132 then
                        7
                      else
                        5
                else
                  if i < 136 then
                    if i < 134 then
                      6
                    else
                      if i < 135 then
                        8
                      else
                        3
                  else
                    if i < 138 then
                      if i < 137 then
                        8
                      else
                        0
                    else
                      if i < 139 then
                        5
                      else
                        6
              else
                if i < 146 then
                  if i < 143 then
                    if i < 141 then
                      4
                    else
                      if i < 142 then
                        1
                      else
                        7
                  else
                    if i < 144 then
                      6
                    else
                      if i < 145 then
                        1
                      else
                        9
                else
                  if i < 149 then
                    if i < 147 then
                      0
                    else
                      if i < 148 then
                        0
                      else
                        0
                  else
                    if i < 151 then
                      if i < 150 then
                        3
                      else
                        5
                    else
                      if i < 152 then
                        3
                      else
                        8
          else
            if i < 179 then
              if i < 166 then
                if i < 159 then
                  if i < 156 then
                    if i < 154 then
                      2
                    else
                      if i < 155 then
                        4
                      else
                        1
                  else
                    if i < 157 then
                      5
                    else
                      if i < 158 then
                        0
                      else
                        1
                else
                  if i < 162 then
                    if i < 160 then
                      0
                    else
                      if i < 161 then
                        2
                      else
                        2
                  else
                    if i < 164 then
                      if i < 163 then
                        6
                      else
                        1
                    else
                      if i < 165 then
                        8
                      else
                        5
              else
                if i < 172 then
                  if i < 169 then
                    if i < 167 then
                      5
                    else
                      if i < 168 then
                        9
                      else
                        5
                  else
                    if i < 170 then
                      4
                    else
                      if i < 171 then
                        6
                      else
                        7
                else
                  if i < 175 then
                    if i < 173 then
                      7
                    else
                      if i < 174 then
                        8
                      else
                        0
                  else
                    if i < 177 then
                      if i < 176 then
                        6
                      else
                        9
                    else
                      if i < 178 then
                        1
                      else
                        9
            else
              if i < 192 then
                if i < 185 then
                  if i < 182 then
                    if i < 180 then
                      9
                    else
                      if i < 181 then
                        5
                      else
                        8
                  else
                    if i < 183 then
                      6
                    else
                      if i < 184 then
                        4
                      else
                        5
                else
                  if i < 188 then
                    if i < 186 then
                      3
                    else
                      if i < 187 then
                        8
                      else
                        0
                  else
                    if i < 190 then
                      if i < 189 then
                        4
                      else
                        3
                    else
                      if i < 191 then
                        1
                      else
                        9
              else
                if i < 198 then
                  if i < 195 then
                    if i < 193 then
                      4
                    else
                      if i < 194 then
                        0
                      else
                        3
                  else
                    if i < 196 then
                      6
                    else
                      if i < 197 then
                        0
                      else
                        9
                else
                  if i < 201 then
                    if i < 199 then
                      8
                    else
                      if i < 200 then
                        9
                      else
                        6
                  else
                    if i < 203 then
                      if i < 202 then
                        0
                      else
                        2
                    else
                      if i < 204 then
                        4
                      else
                        0
      else
        if i < 307 then
          if i < 256 then
            if i < 230 then
              if i < 217 then
                if i < 211 then
                  if i < 208 then
                    if i < 206 then
                      8
                    else
                      if i < 207 then
                        7
                      else
                        8
                  else
                    if i < 209 then
                      3
                    else
                      if i < 210 then
                        6
                      else
                        1
                else
                  if i < 214 then
                    if i < 212 then
                      9
                    else
                      if i < 213 then
                        5
                      else
                        6
                  else
                    if i < 215 then
                      4
                    else
                      if i < 216 then
                        6
                      else
                        0
              else
                if i < 223 then
                  if i < 220 then
                    if i < 218 then
                      6
                    else
                      if i < 219 then
                        5
                      else
                        4
                  else
                    if i < 221 then
                      2
                    else
                      if i < 222 then
                        4
                      else
                        2
                else
                  if i < 226 then
                    if i < 224 then
                      4
                    else
                      if i < 225 then
                        8
                      else
                        4
                  else
                    if i < 228 then
                      if i < 227 then
                        0
                      else
                        6
                    else
                      if i < 229 then
                        3
                      else
                        9
            else
              if i < 243 then
                if i < 236 then
                  if i < 233 then
                    if i < 231 then
                      2
                    else
                      if i < 232 then
                        7
                      else
                        1
                  else
                    if i < 234 then
                      3
                    else
                      if i < 235 then
                        9
                      else
                        3
                else
                  if i < 239 then
                    if i < 237 then
                      5
                    else
                      if i < 238 then
                        1
                      else
                        0
                  else
                    if i < 241 then
                      if i < 240 then
                        1
                      else
                        8
                    else
                      if i < 242 then
                        6
                      else
                        5
              else
                if i < 249 then
                  if i < 246 then
                    if i < 244 then
                      7
                    else
                      if i < 245 then
                        8
                      else
                        9
                  else
                    if i < 247 then
                      7
                    else
                      if i < 248 then
                        7
                      else
                        8
                else
                  if i < 252 then
                    if i < 250 then
                      6
                    else
                      if i < 251 then
                        8
                      else
                        6
                  else
                    if i < 254 then
                      if i < 253 then
                        6
                      else
                        7
                    else
                      if i < 255 then
                        5
                      else
                        7
          else
            if i < 281 then
              if i < 268 then
                if i < 262 then
                  if i < 259 then
                    if i < 257 then
                      0
                    else
                      if i < 258 then
                        0
                      else
                        2
                  else
                    if i < 260 then
                      3
                    else
                      if i < 261 then
                        1
                      else
                        7
                else
                  if i < 265 then
                    if i < 263 then
                      4
                    else
                      if i < 264 then
                        0
                      else
                        8
                  else
                    if i < 266 then
                      4
                    else
                      if i < 267 then
                        3
                      else
                        9
              else
                if i < 274 then
                  if i < 271 then
                    if i < 269 then
                      4
                    else
                      if i < 270 then
                        5
                      else
                        0
                  else
                    if i < 272 then
                      6
                    else
                      if i < 273 then
                        4
                      else
                        2
                else
                  if i < 277 then
                    if i < 275 then
                      4
                    else
                      if i < 276 then
                        2
                      else
                        4
                  else
                    if i < 279 then
                      if i < 278 then
                        8
                      else
                        8
                    else
                      if i < 280 then
                        5
                      else
                        9
            else
              if i < 294 then
                if i < 287 then
                  if i < 284 then
                    if i < 282 then
                      6
                    else
                      if i < 283 then
                        0
                      else
                        9
                  else
                    if i < 285 then
                      4
                    else
                      if i < 286 then
                        9
                      else
                        5
                else
                  if i < 290 then
                    if i < 288 then
                      2
                    else
                      if i < 289 then
                        7
                      else
                        6
                  else
                    if i < 292 then
                      if i < 291 then
                        2
                      else
                        4
                    else
                      if i < 293 then
                        7
                      else
                        5
              else
                if i < 300 then
                  if i < 297 then
                    if i < 295 then
                      7
                    else
                      if i < 296 then
                        2
                      else
                        3
                  else
                    if i < 298 then
                      1
                    else
                      if i < 299 then
                        2
                      else
                        4
                else
                  if i < 303 then
                    if i < 301 then
                      9
                    else
                      if i < 302 then
                        3
                      else
                        4
                  else
                    if i < 305 then
                      if i < 304 then
                        0
                      else
                        4
                    else
                      if i < 306 then
                        5
                      else
                        3
        else
          if i < 358 then
            if i < 332 then
              if i < 319 then
                if i < 313 then
                  if i < 310 then
                    if i < 308 then
                      7
                    else
                      if i < 309 then
                        4
                      else
                        7
                  else
                    if i < 311 then
                      5
                    else
                      if i < 312 then
                        2
                      else
                        2
                else
                  if i < 316 then
                    if i < 314 then
                      1
                    else
                      if i < 315 then
                        5
                      else
                        3
                  else
                    if i < 317 then
                      1
                    else
                      if i < 318 then
                        9
                      else
                        1
              else
                if i < 325 then
                  if i < 322 then
                    if i < 320 then
                      8
                    else
                      if i < 321 then
                        2
                      else
                        6
                  else
                    if i < 323 then
                      3
                    else
                      if i < 324 then
                        4
                      else
                        8
                else
                  if i < 328 then
                    if i < 326 then
                      0
                    else
                      if i < 327 then
                        3
                      else
                        7
                  else
                    if i < 330 then
                      if i < 329 then
                        6
                      else
                        5
                    else
                      if i < 331 then
                        5
                      else
                        5
            else
              if i < 345 then
                if i < 338 then
                  if i < 335 then
                    if i < 333 then
                      3
                    else
                      if i < 334 then
                        7
                      else
                        7
                  else
                    if i < 336 then
                      3
                    else
                      if i < 337 then
                        2
                      else
                        0
                else
                  if i < 341 then
                    if i < 339 then
                      7
                    else
                      if i < 340 then
                        0
                      else
                        8
                  else
                    if i < 343 then
                      if i < 342 then
                        6
                      else
                        7
                    else
                      if i < 344 then
                        4
                      else
                        7
              else
                if i < 351 then
                  if i < 348 then
                    if i < 346 then
                      8
                    else
                      if i < 347 then
                        0
                      else
                        3
                  else
                    if i < 349 then
                      0
                    else
                      if i < 350 then
                        8
                      else
                        2
                else
                  if i < 354 then
                    if i < 352 then
                      0
                    else
                      if i < 353 then
                        0
                      else
                        9
                  else
                    if i < 356 then
                      if i < 355 then
                        5
                      else
                        6
                    else
                      if i < 357 then
                        1
                      else
                        9
          else
            if i < 384 then
              if i < 371 then
                if i < 364 then
                  if i < 361 then
                    if i < 359 then
                      8
                    else
                      if i < 360 then
                        1
                      else
                        1
                  else
                    if i < 362 then
                      8
                    else
                      if i < 363 then
                        6
                      else
                        4
                else
                  if i < 367 then
                    if i < 365 then
                      7
                    else
                      if i < 366 then
                        5
                      else
                        0
                  else
                    if i < 369 then
                      if i < 368 then
                        6
                      else
                        1
                    else
                      if i < 370 then
                        4
                      else
                        2
              else
                if i < 377 then
                  if i < 374 then
                    if i < 372 then
                      3
                    else
                      if i < 373 then
                        1
                      else
                        9
                  else
                    if i < 375 then
                      4
                    else
                      if i < 376 then
                        2
                      else
                        5
                else
                  if i < 380 then
                    if i < 378 then
                      8
                    else
                      if i < 379 then
                        0
                      else
                        6
                  else
                    if i < 382 then
                      if i < 381 then
                        0
                      else
                        0
                    else
                      if i < 383 then
                        0
                      else
                        4
            else
              if i < 397 then
                if i < 390 then
                  if i < 387 then
                    if i < 385 then
                      4
                    else
                      if i < 386 then
                        0
                      else
                        3
                  else
                    if i < 388 then
                      4
                    else
                      if i < 389 then
                        2
                      else
                        8
                else
                  if i < 393 then
                    if i < 391 then
                      4
                    else
                      if i < 392 then
                        2
                      else
                        4
                  else
                    if i < 395 then
                      if i < 394 then
                        2
                      else
                        8
                    else
                      if i < 396 then
                        8
                      else
                        0
              else
                if i < 403 then
                  if i < 400 then
                    if i < 398 then
                      8
                    else
                      if i < 399 then
                        8
                      else
                        2
                  else
                    if i < 401 then
                      8
                    else
                      if i < 402 then
                        1
                      else
                        1
                else
                  if i < 406 then
                    if i < 404 then
                      3
                    else
                      if i < 405 then
                        9
                      else
                        4
                  else
                    if i < 408 then
                      if i < 407 then
                        0
                      else
                        6
                    else
                      if i < 409 then
                        4
                      else
                        6
    else
      if i < 615 then
        if i < 512 then
          if i < 461 then
            if i < 435 then
              if i < 422 then
                if i < 416 then
                  if i < 413 then
                    if i < 411 then
                      2
                    else
                      if i < 412 then
                        6
                      else
                        3
                  else
                    if i < 414 then
                      5
                    else
                      if i < 415 then
                        1
                      else
                        5
                else
                  if i < 419 then
                    if i < 417 then
                      8
                    else
                      if i < 418 then
                        2
                      else
                        2
                  else
                    if i < 420 then
                      2
                    else
                      if i < 421 then
                        8
                      else
                        1
              else
                if i < 428 then
                  if i < 425 then
                    if i < 423 then
                      8
                    else
                      if i < 424 then
                        8
                      else
                        0
                  else
                    if i < 426 then
                      9
                    else
                      if i < 427 then
                        8
                      else
                        2
                else
                  if i < 431 then
                    if i < 429 then
                      4
                    else
                      if i < 430 then
                        2
                      else
                        4
                  else
                    if i < 433 then
                      if i < 432 then
                        8
                      else
                        1
                    else
                      if i < 434 then
                        3
                      else
                        3
            else
              if i < 448 then
                if i < 441 then
                  if i < 438 then
                    if i < 436 then
                      1
                    else
                      if i < 437 then
                        5
                      else
                        3
                  else
                    if i < 439 then
                      9
                    else
                      if i < 440 then
                        9
                      else
                        0
                else
                  if i < 444 then
                    if i < 442 then
                      7
                    else
                      if i < 443 then
                        0
                      else
                        7
                  else
                    if i < 446 then
                      if i < 445 then
                        5
                      else
                        3
                    else
                      if i < 447 then
                        4
                      else
                        8
              else
                if i < 454 then
                  if i < 451 then
                    if i < 449 then
                      0
                    else
                      if i < 450 then
                        3
                      else
                        3
                  else
                    if i < 452 then
                      4
                    else
                      if i < 453 then
                        1
                      else
                        7
                else
                  if i < 457 then
                    if i < 455 then
                      0
                    else
                      if i < 456 then
                        4
                      else
                        6
                  else
                    if i < 459 then
                      if i < 458 then
                        5
                      else
                        6
                    else
                      if i < 460 then
                        8
                      else
                        2
          else
            if i < 486 then
              if i < 473 then
                if i < 467 then
                  if i < 464 then
                    if i < 462 then
                      1
                    else
                      if i < 463 then
                        8
                      else
                        9
                  else
                    if i < 465 then
                      0
                    else
                      if i < 466 then
                        6
                      else
                        6
                else
                  if i < 470 then
                    if i < 468 then
                      8
                    else
                      if i < 469 then
                        0
                      else
                        1
                  else
                    if i < 471 then
                      2
                    else
                      if i < 472 then
                        8
                      else
                        0
              else
                if i < 479 then
                  if i < 476 then
                    if i < 474 then
                      2
                    else
                      if i < 475 then
                        0
                      else
                        8
                  else
                    if i < 477 then
                      7
                    else
                      if i < 478 then
                        5
                      else
                        7
                else
                  if i < 482 then
                    if i < 480 then
                      5
                    else
                      if i < 481 then
                        7
                      else
                        0
                  else
                    if i < 484 then
                      if i < 483 then
                        7
                      else
                        0
                    else
                      if i < 485 then
                        3
                      else
                        4
            else
              if i < 499 then
                if i < 492 then
                  if i < 489 then
                    if i < 487 then
                      7
                    else
                      if i < 488 then
                        6
                      else
                        2
                  else
                    if i < 490 then
                      5
                    else
                      if i < 491 then
                        5
                      else
                        6
                else
                  if i < 495 then
                    if i < 493 then
                      6
                    else
                      if i < 494 then
                        6
                      else
                        3
                  else
                    if i < 497 then
                      if i < 496 then
                        1
                      else
                        9
                    else
                      if i < 498 then
                        3
                      else
                        2
              else
                if i < 505 then
                  if i < 502 then
                    if i < 500 then
                      6
                    else
                      if i < 501 then
                        3
                      else
                        8
                  else
                    if i < 503 then
                      1
                    else
                      if i < 504 then
                        9
                      else
                        0
                else
                  if i < 508 then
                    if i < 506 then
                      3
                    else
                      if i < 507 then
                        6
                      else
                        2
                  else
                    if i < 510 then
                      if i < 509 then
                        1
                      else
                        1
                    else
                      if i < 511 then
                        5
                      else
                        7
        else
          if i < 563 then
            if i < 537 then
              if i < 524 then
                if i < 518 then
                  if i < 515 then
                    if i < 513 then
                      5
                    else
                      if i < 514 then
                        7
                      else
                        2
                  else
                    if i < 516 then
                      5
                    else
                      if i < 517 then
                        4
                      else
                        0
                else
                  if i < 521 then
                    if i < 519 then
                      5
                    else
                      if i < 520 then
                        4
                      else
                        8
                  else
                    if i < 522 then
                      3
                    else
                      if i < 523 then
                        3
                      else
                        2
              else
                if i < 530 then
                  if i < 527 then
                    if i < 525 then
                      3
                    else
                      if i < 526 then
                        2
                      else
                        6
                  else
                    if i < 528 then
                      5
                    else
                      if i < 529 then
                        8
                      else
                        4
                else
                  if i < 533 then
                    if i < 531 then
                      2
                    else
                      if i < 532 then
                        6
                      else
                        6
                  else
                    if i < 535 then
                      if i < 534 then
                        2
                      else
                        6
                    else
                      if i < 536 then
                        9
                      else
                        4
            else
              if i < 550 then
                if i < 543 then
                  if i < 540 then
                    if i < 538 then
                      8
                    else
                      if i < 539 then
                        0
                      else
                        7
                  else
                    if i < 541 then
                      9
                    else
                      if i < 542 then
                        5
                      else
                        8
                else
                  if i < 546 then
                    if i < 544 then
                      8
                    else
                      if i < 545 then
                        4
                      else
                        2
                  else
                    if i < 548 then
                      if i < 547 then
                        4
                      else
                        2
                    else
                      if i < 549 then
                        4
                      else
                        6
              else
                if i < 556 then
                  if i < 553 then
                    if i < 551 then
                      0
                    else
                      if i < 552 then
                        5
                      else
                        4
                  else
                    if i < 554 then
                      9
                    else
                      if i < 555 then
                        3
                      else
                        4
                else
                  if i < 559 then
                    if i < 557 then
                      7
                    else
                      if i < 558 then
                        9
                      else
                        3
                  else
                    if i < 561 then
                      if i < 560 then
                        8
                      else
                        1
                    else
                      if i < 562 then
                        3
                      else
                        3
          else
            if i < 589 then
              if i < 576 then
                if i < 569 then
                  if i < 566 then
                    if i < 564 then
                      0
                    else
                      if i < 565 then
                        0
                      else
                        6
                  else
                    if i < 567 then
                      4
                    else
                      if i < 568 then
                        8
                      else
                        6
                else
                  if i < 572 then
                    if i < 570 then
                      6
                    else
                      if i < 571 then
                        9
                      else
                        6
                  else
                    if i < 574 then
                      if i < 573 then
                        7
                      else
                        7
                    else
                      if i < 575 then
                        7
                      else
                        8
              else
                if i < 582 then
                  if i < 579 then
                    if i < 577 then
                      9
                    else
                      if i < 578 then
                        7
                      else
                        4
                  else
                    if i < 580 then
                      7
                    else
                      if i < 581 then
                        8
                      else
                        0
                else
                  if i < 585 then
                    if i < 583 then
                      0
                    else
                      if i < 584 then
                        2
                      else
                        5
                  else
                    if i < 587 then
                      if i < 586 then
                        2
                      else
                        9
                    else
                      if i < 588 then
                        3
                      else
                        1
            else
              if i < 602 then
                if i < 595 then
                  if i < 592 then
                    if i < 590 then
                      7
                    else
                      if i < 591 then
                        3
                      else
                        9
                  else
                    if i < 593 then
                      3
                    else
                      if i < 594 then
                        6
                      else
                        0
                else
                  if i < 598 then
                    if i < 596 then
                      5
                    else
                      if i < 597 then
                        8
                      else
                        4
                  else
                    if i < 600 then
                      if i < 599 then
                        2
                      else
                        4
                    else
                      if i < 601 then
                        1
                      else
                        3
              else
                if i < 608 then
                  if i < 605 then
                    if i < 603 then
                      6
                    else
                      if i < 604 then
                        6
                      else
                        0
                  else
                    if i < 606 then
                      7
                    else
                      if i < 607 then
                        4
                      else
                        5
                else
                  if i < 611 then
                    if i < 609 then
                      5
                    else
                      if i < 610 then
                        0
                      else
                        2
                  else
                    if i < 613 then
                      if i < 612 then
                        5
                      else
                        3
                    else
                      if i < 614 then
                        9
                      else
                        6
      else
        if i < 718 then
          if i < 666 then
            if i < 640 then
              if i < 627 then
                if i < 621 then
                  if i < 618 then
                    if i < 616 then
                      7
                    else
                      if i < 617 then
                        0
                      else
                        5
                  else
                    if i < 619 then
                      3
                    else
                      if i < 620 then
                        0
                      else
                        6
                else
                  if i < 624 then
                    if i < 622 then
                      8
                    else
                      if i < 623 then
                        7
                      else
                        9
                  else
                    if i < 625 then
                      0
                    else
                      if i < 626 then
                        6
                      else
                        3
              else
                if i < 633 then
                  if i < 630 then
                    if i < 628 then
                      1
                    else
                      if i < 629 then
                        5
                      else
                        8
                  else
                    if i < 631 then
                      0
                    else
                      if i < 632 then
                        3
                      else
                        4
                else
                  if i < 636 then
                    if i < 634 then
                      0
                    else
                      if i < 635 then
                        9
                      else
                        3
                  else
                    if i < 638 then
                      if i < 637 then
                        5
                      else
                        5
                    else
                      if i < 639 then
                        6
                      else
                        8
            else
              if i < 653 then
                if i < 646 then
                  if i < 643 then
                    if i < 641 then
                      4
                    else
                      if i < 642 then
                        8
                      else
                        9
                  else
                    if i < 644 then
                      2
                    else
                      if i < 645 then
                        9
                      else
                        6
                else
                  if i < 649 then
                    if i < 647 then
                      1
                    else
                      if i < 648 then
                        7
                      else
                        7
                  else
                    if i < 651 then
                      if i < 650 then
                        8
                      else
                        6
                    else
                      if i < 652 then
                        3
                      else
                        5
              else
                if i < 659 then
                  if i < 656 then
                    if i < 654 then
                      9
                    else
                      if i < 655 then
                        5
                      else
                        5
                  else
                    if i < 657 then
                      7
                    else
                      if i < 658 then
                        2
                      else
                        6
                else
                  if i < 662 then
                    if i < 660 then
                      2
                    else
                      if i < 661 then
                        2
                      else
                        9
                  else
                    if i < 664 then
                      if i < 663 then
                        0
                      else
                        1
                    else
                      if i < 665 then
                        5
                      else
                        1
          else
            if i < 692 then
              if i < 679 then
                if i < 672 then
                  if i < 669 then
                    if i < 667 then
                      4
                    else
                      if i < 668 then
                        2
                      else
                        8
                  else
                    if i < 670 then
                      3
                    else
                      if i < 671 then
                        5
                      else
                        2
                else
                  if i < 675 then
                    if i < 673 then
                      1
                    else
                      if i < 674 then
                        1
                      else
                        0
                  else
                    if i < 677 then
                      if i < 676 then
                        9
                      else
                        0
                    else
                      if i < 678 then
                        5
                      else
                        8
              else
                if i < 685 then
                  if i < 682 then
                    if i < 680 then
                      2
                    else
                      if i < 681 then
                        4
                      else
                        6
                  else
                    if i < 683 then
                      4
                    else
                      if i < 684 then
                        9
                      else
                        7
                else
                  if i < 688 then
                    if i < 686 then
                      4
                    else
                      if i < 687 then
                        8
                      else
                        6
                  else
                    if i < 690 then
                      if i < 689 then
                        6
                      else
                        7
                    else
                      if i < 691 then
                        8
                      else
                        2
            else
              if i < 705 then
                if i < 698 then
                  if i < 695 then
                    if i < 693 then
                      8
                    else
                      if i < 694 then
                        7
                      else
                        9
                  else
                    if i < 696 then
                      1
                    else
                      if i < 697 then
                        4
                      else
                        6
                else
                  if i < 701 then
                    if i < 699 then
                      2
                    else
                      if i < 700 then
                        3
                      else
                        2
                  else
                    if i < 703 then
                      if i < 702 then
                        8
                      else
                        9
                    else
                      if i < 704 then
                        7
                      else
                        4
              else
                if i < 711 then
                  if i < 708 then
                    if i < 706 then
                      0
                    else
                      if i < 707 then
                        4
                      else
                        6
                  else
                    if i < 709 then
                      0
                    else
                      if i < 710 then
                        8
                      else
                        2
                else
                  if i < 714 then
                    if i < 712 then
                      9
                    else
                      if i < 713 then
                        0
                      else
                        3
                  else
                    if i < 716 then
                      if i < 715 then
                        6
                      else
                        3
                    else
                      if i < 717 then
                        5
                      else
                        5
        else
          if i < 769 then
            if i < 743 then
              if i < 730 then
                if i < 724 then
                  if i < 721 then
                    if i < 719 then
                      5
                    else
                      if i < 720 then
                        3
                      else
                        6
                  else
                    if i < 722 then
                      9
                    else
                      if i < 723 then
                        9
                      else
                        2
                else
                  if i < 727 then
                    if i < 725 then
                      6
                    else
                      if i < 726 then
                        7
                      else
                        1
                  else
                    if i < 728 then
                      1
                    else
                      if i < 729 then
                        3
                      else
                        6
              else
                if i < 736 then
                  if i < 733 then
                    if i < 731 then
                      0
                    else
                      if i < 732 then
                        2
                      else
                        5
                  else
                    if i < 734 then
                      3
                    else
                      if i < 735 then
                        0
                      else
                        2
                else
                  if i < 739 then
                    if i < 737 then
                      6
                    else
                      if i < 738 then
                        7
                      else
                        9
                  else
                    if i < 741 then
                      if i < 740 then
                        7
                      else
                        9
                    else
                      if i < 742 then
                        7
                      else
                        9
            else
              if i < 756 then
                if i < 749 then
                  if i < 746 then
                    if i < 744 then
                      6
                    else
                      if i < 745 then
                        4
                      else
                        8
                  else
                    if i < 747 then
                      1
                    else
                      if i < 748 then
                        5
                      else
                        1
                else
                  if i < 752 then
                    if i < 750 then
                      2
                    else
                      if i < 751 then
                        0
                      else
                        2
                  else
                    if i < 754 then
                      if i < 753 then
                        0
                      else
                        0
                    else
                      if i < 755 then
                        0
                      else
                        4
              else
                if i < 762 then
                  if i < 759 then
                    if i < 757 then
                      3
                    else
                      if i < 758 then
                        3
                      else
                        2
                  else
                    if i < 760 then
                      6
                    else
                      if i < 761 then
                        3
                      else
                        7
                else
                  if i < 765 then
                    if i < 763 then
                      7
                    else
                      if i < 764 then
                        1
                      else
                        8
                  else
                    if i < 767 then
                      if i < 766 then
                        8
                      else
                        6
                    else
                      if i < 768 then
                        0
                      else
                        6
          else
            if i < 795 then
              if i < 782 then
                if i < 775 then
                  if i < 772 then
                    if i < 770 then
                      2
                    else
                      if i < 771 then
                        3
                      else
                        9
                  else
                    if i < 773 then
                      3
                    else
                      if i < 774 then
                        6
                      else
                        2
                else
                  if i < 778 then
                    if i < 776 then
                      4
                    else
                      if i < 777 then
                        3
                      else
                        3
                  else
                    if i < 780 then
                      if i < 779 then
                        1
                      else
                        2
                    else
                      if i < 781 then
                        4
                      else
                        2
              else
                if i < 788 then
                  if i < 785 then
                    if i < 783 then
                      7
                    else
                      if i < 784 then
                        2
                      else
                        9
                  else
                    if i < 786 then
                      5
                    else
                      if i < 787 then
                        7
                      else
                        7
                else
                  if i < 791 then
                    if i < 789 then
                      2
                    else
                      if i < 790 then
                        7
                      else
                        2
                  else
                    if i < 793 then
                      if i < 792 then
                        4
                      else
                        8
                    else
                      if i < 794 then
                        2
                      else
                        0
            else
              if i < 808 then
                if i < 801 then
                  if i < 798 then
                    if i < 796 then
                      3
                    else
                      if i < 797 then
                        3
                      else
                        1
                  else
                    if i < 799 then
                      3
                    else
                      if i < 800 then
                        7
                      else
                        4
                else
                  if i < 804 then
                    if i < 802 then
                      4
                    else
                      if i < 803 then
                        6
                      else
                        3
                  else
                    if i < 806 then
                      if i < 805 then
                        8
                      else
                        8
                    else
                      if i < 807 then
                        7
                      else
                        1
              else
                if i < 814 then
                  if i < 811 then
                    if i < 809 then
                      9
                    else
                      if i < 810 then
                        2
                      else
                        2
                  else
                    if i < 812 then
                      6
                    else
                      if i < 813 then
                        2
                      else
                        1
                else
                  if i < 817 then
                    if i < 815 then
                      2
                    else
                      if i < 816 then
                        6
                      else
                        0
                  else
                    if i < 819 then
                      if i < 818 then
                        0
                      else
                        6
                    else
                      if i < 820 then
                        9
                      else
                        7
  else 0

def targetDigits (i : Nat) : Nat :=
  if i<822 then
    if i < 411 then
      if i < 205 then
        if i < 102 then
          if i < 51 then
            if i < 25 then
              if i < 12 then
                if i < 6 then
                  if i < 3 then
                    if i < 1 then
                      4
                    else
                      if i < 2 then
                        9
                      else
                        2
                  else
                    if i < 4 then
                      0
                    else
                      if i < 5 then
                        0
                      else
                        2
                else
                  if i < 9 then
                    if i < 7 then
                      5
                    else
                      if i < 8 then
                        3
                      else
                        5
                  else
                    if i < 10 then
                      2
                    else
                      if i < 11 then
                        4
                      else
                        4
              else
                if i < 18 then
                  if i < 15 then
                    if i < 13 then
                      9
                    else
                      if i < 14 then
                        3
                      else
                        3
                  else
                    if i < 16 then
                      7
                    else
                      if i < 17 then
                        7
                      else
                        7
                else
                  if i < 21 then
                    if i < 19 then
                      3
                    else
                      if i < 20 then
                        9
                      else
                        8
                  else
                    if i < 23 then
                      if i < 22 then
                        3
                      else
                        6
                    else
                      if i < 24 then
                        2
                      else
                        7
            else
              if i < 38 then
                if i < 31 then
                  if i < 28 then
                    if i < 26 then
                      7
                    else
                      if i < 27 then
                        0
                      else
                        4
                  else
                    if i < 29 then
                      6
                    else
                      if i < 30 then
                        9
                      else
                        4
                else
                  if i < 34 then
                    if i < 32 then
                      3
                    else
                      if i < 33 then
                        4
                      else
                        5
                  else
                    if i < 36 then
                      if i < 35 then
                        5
                      else
                        1
                    else
                      if i < 37 then
                        9
                      else
                        5
              else
                if i < 44 then
                  if i < 41 then
                    if i < 39 then
                      5
                    else
                      if i < 40 then
                        4
                      else
                        8
                  else
                    if i < 42 then
                      4
                    else
                      if i < 43 then
                        1
                      else
                        6
                else
                  if i < 47 then
                    if i < 45 then
                      6
                    else
                      if i < 46 then
                        9
                      else
                        4
                  else
                    if i < 49 then
                      if i < 48 then
                        1
                      else
                        8
                    else
                      if i < 50 then
                        9
                      else
                        7
          else
            if i < 76 then
              if i < 63 then
                if i < 57 then
                  if i < 54 then
                    if i < 52 then
                      4
                    else
                      if i < 53 then
                        2
                      else
                        1
                  else
                    if i < 55 then
                      2
                    else
                      if i < 56 then
                        6
                      else
                        7
                else
                  if i < 60 then
                    if i < 58 then
                      3
                    else
                      if i < 59 then
                        4
                      else
                        6
                  else
                    if i < 61 then
                      7
                    else
                      if i < 62 then
                        1
                      else
                        4
              else
                if i < 69 then
                  if i < 66 then
                    if i < 64 then
                      7
                    else
                      if i < 65 then
                        6
                      else
                        7
                  else
                    if i < 67 then
                      0
                    else
                      if i < 68 then
                        0
                      else
                        0
                else
                  if i < 72 then
                    if i < 70 then
                      4
                    else
                      if i < 71 then
                        0
                      else
                        4
                  else
                    if i < 74 then
                      if i < 73 then
                        2
                      else
                        1
                    else
                      if i < 75 then
                        4
                      else
                        5
            else
              if i < 89 then
                if i < 82 then
                  if i < 79 then
                    if i < 77 then
                      9
                    else
                      if i < 78 then
                        3
                      else
                        9
                  else
                    if i < 80 then
                      4
                    else
                      if i < 81 then
                        8
                      else
                        6
                else
                  if i < 85 then
                    if i < 83 then
                      0
                    else
                      if i < 84 then
                        6
                      else
                        3
                  else
                    if i < 87 then
                      if i < 86 then
                        4
                      else
                        0
                    else
                      if i < 88 then
                        6
                      else
                        9
              else
                if i < 95 then
                  if i < 92 then
                    if i < 90 then
                      4
                    else
                      if i < 91 then
                        0
                      else
                        2
                  else
                    if i < 93 then
                      7
                    else
                      if i < 94 then
                        2
                      else
                        3
                else
                  if i < 98 then
                    if i < 96 then
                      5
                    else
                      if i < 97 then
                        2
                      else
                        5
                  else
                    if i < 100 then
                      if i < 99 then
                        9
                      else
                        8
                    else
                      if i < 101 then
                        2
                      else
                        7
        else
          if i < 153 then
            if i < 127 then
              if i < 114 then
                if i < 108 then
                  if i < 105 then
                    if i < 103 then
                      0
                    else
                      if i < 104 then
                        1
                      else
                        2
                  else
                    if i < 106 then
                      8
                    else
                      if i < 107 then
                        2
                      else
                        6
                else
                  if i < 111 then
                    if i < 109 then
                      0
                    else
                      if i < 110 then
                        8
                      else
                        5
                  else
                    if i < 112 then
                      7
                    else
                      if i < 113 then
                        1
                      else
                        2
              else
                if i < 120 then
                  if i < 117 then
                    if i < 115 then
                      8
                    else
                      if i < 116 then
                        9
                      else
                        7
                  else
                    if i < 118 then
                      4
                    else
                      if i < 119 then
                        9
                      else
                        7
                else
                  if i < 123 then
                    if i < 121 then
                      5
                    else
                      if i < 122 then
                        6
                      else
                        5
                  else
                    if i < 125 then
                      if i < 124 then
                        2
                      else
                        8
                    else
                      if i < 126 then
                        3
                      else
                        9
            else
              if i < 140 then
                if i < 133 then
                  if i < 130 then
                    if i < 128 then
                      4
                    else
                      if i < 129 then
                        6
                      else
                        6
                  else
                    if i < 131 then
                      7
                    else
                      if i < 132 then
                        5
                      else
                        2
                else
                  if i < 136 then
                    if i < 134 then
                      3
                    else
                      if i < 135 then
                        7
                      else
                        8
                  else
                    if i < 138 then
                      if i < 137 then
                        5
                      else
                        0
                    else
                      if i < 139 then
                        0
                      else
                        3
              else
                if i < 146 then
                  if i < 143 then
                    if i < 141 then
                      9
                    else
                      if i < 142 then
                        3
                      else
                        5
                  else
                    if i < 144 then
                      2
                    else
                      if i < 145 then
                        2
                      else
                        8
                else
                  if i < 149 then
                    if i < 147 then
                      1
                    else
                      if i < 148 then
                        1
                      else
                        1
                  else
                    if i < 151 then
                      if i < 150 then
                        5
                      else
                        0
                    else
                      if i < 152 then
                        7
                      else
                        6
          else
            if i < 179 then
              if i < 166 then
                if i < 159 then
                  if i < 156 then
                    if i < 154 then
                      5
                    else
                      if i < 155 then
                        8
                      else
                        2
                  else
                    if i < 157 then
                      0
                    else
                      if i < 158 then
                        2
                      else
                        1
                else
                  if i < 162 then
                    if i < 160 then
                      9
                    else
                      if i < 161 then
                        4
                      else
                        4
                  else
                    if i < 164 then
                      if i < 163 then
                        2
                      else
                        4
                    else
                      if i < 165 then
                        5
                      else
                        1
              else
                if i < 172 then
                  if i < 169 then
                    if i < 167 then
                      1
                    else
                      if i < 168 then
                        9
                      else
                        1
                  else
                    if i < 170 then
                      8
                    else
                      if i < 171 then
                        2
                      else
                        6
                else
                  if i < 175 then
                    if i < 173 then
                      5
                    else
                      if i < 174 then
                        6
                      else
                        2
                  else
                    if i < 177 then
                      if i < 176 then
                        2
                      else
                        9
                    else
                      if i < 178 then
                        4
                      else
                        8
            else
              if i < 192 then
                if i < 185 then
                  if i < 182 then
                    if i < 180 then
                      8
                    else
                      if i < 181 then
                        0
                      else
                        7
                  else
                    if i < 183 then
                      3
                    else
                      if i < 184 then
                        0
                      else
                        1
                else
                  if i < 188 then
                    if i < 186 then
                      7
                    else
                      if i < 187 then
                        7
                      else
                        1
                  else
                    if i < 190 then
                      if i < 189 then
                        8
                      else
                        6
                    else
                      if i < 191 then
                        1
                      else
                        7
              else
                if i < 198 then
                  if i < 195 then
                    if i < 193 then
                      0
                    else
                      if i < 194 then
                        2
                      else
                        6
                  else
                    if i < 196 then
                      2
                    else
                      if i < 197 then
                        1
                      else
                        8
                else
                  if i < 201 then
                    if i < 199 then
                      6
                    else
                      if i < 200 then
                        8
                      else
                        3
                  else
                    if i < 203 then
                      if i < 202 then
                        1
                      else
                        5
                    else
                      if i < 204 then
                        9
                      else
                        0
      else
        if i < 308 then
          if i < 256 then
            if i < 230 then
              if i < 217 then
                if i < 211 then
                  if i < 208 then
                    if i < 206 then
                      5
                    else
                      if i < 207 then
                        4
                      else
                        8
                  else
                    if i < 209 then
                      7
                    else
                      if i < 210 then
                        1
                      else
                        4
                else
                  if i < 214 then
                    if i < 212 then
                      9
                    else
                      if i < 213 then
                        0
                      else
                        2
                  else
                    if i < 215 then
                      9
                    else
                      if i < 216 then
                        3
                      else
                        1
              else
                if i < 223 then
                  if i < 220 then
                    if i < 218 then
                      2
                    else
                      if i < 219 then
                        2
                      else
                        8
                  else
                    if i < 221 then
                      3
                    else
                      if i < 222 then
                        8
                      else
                        4
                else
                  if i < 226 then
                    if i < 224 then
                      8
                    else
                      if i < 225 then
                        6
                      else
                        0
                  else
                    if i < 228 then
                      if i < 227 then
                        1
                      else
                        2
                    else
                      if i < 229 then
                        7
                      else
                        8
            else
              if i < 243 then
                if i < 236 then
                  if i < 233 then
                    if i < 231 then
                      6
                    else
                      if i < 232 then
                        4
                      else
                        3
                  else
                    if i < 234 then
                      6
                    else
                      if i < 235 then
                        8
                      else
                        6
                else
                  if i < 239 then
                    if i < 237 then
                      0
                    else
                      if i < 238 then
                        4
                      else
                        0
                  else
                    if i < 241 then
                      if i < 240 then
                        1
                      else
                        6
                    else
                      if i < 242 then
                        4
                      else
                        0
              else
                if i < 249 then
                  if i < 246 then
                    if i < 244 then
                      5
                    else
                      if i < 245 then
                        8
                      else
                        8
                  else
                    if i < 247 then
                      5
                    else
                      if i < 248 then
                        5
                      else
                        6
                else
                  if i < 252 then
                    if i < 250 then
                      3
                    else
                      if i < 251 then
                        8
                      else
                        3
                  else
                    if i < 254 then
                      if i < 253 then
                        3
                      else
                        6
                    else
                      if i < 255 then
                        0
                      else
                        4
          else
            if i < 282 then
              if i < 269 then
                if i < 262 then
                  if i < 259 then
                    if i < 257 then
                      1
                    else
                      if i < 258 then
                        0
                      else
                        5
                  else
                    if i < 260 then
                      6
                    else
                      if i < 261 then
                        2
                      else
                        5
                else
                  if i < 265 then
                    if i < 263 then
                      8
                    else
                      if i < 264 then
                        9
                      else
                        5
                  else
                    if i < 267 then
                      if i < 266 then
                        9
                      else
                        6
                    else
                      if i < 268 then
                        8
                      else
                        9
              else
                if i < 275 then
                  if i < 272 then
                    if i < 270 then
                      0
                    else
                      if i < 271 then
                        1
                      else
                        2
                  else
                    if i < 273 then
                      9
                    else
                      if i < 274 then
                        4
                      else
                        8
                else
                  if i < 278 then
                    if i < 276 then
                      4
                    else
                      if i < 277 then
                        8
                      else
                        6
                  else
                    if i < 280 then
                      if i < 279 then
                        7
                      else
                        1
                    else
                      if i < 281 then
                        9
                      else
                        4
            else
              if i < 295 then
                if i < 288 then
                  if i < 285 then
                    if i < 283 then
                      1
                    else
                      if i < 284 then
                        7
                      else
                        9
                  else
                    if i < 286 then
                      8
                    else
                      if i < 287 then
                        2
                      else
                        5
                else
                  if i < 291 then
                    if i < 289 then
                      3
                    else
                      if i < 290 then
                        3
                      else
                        5
                  else
                    if i < 293 then
                      if i < 292 then
                        8
                      else
                        5
                    else
                      if i < 294 then
                        1
                      else
                        4
              else
                if i < 301 then
                  if i < 298 then
                    if i < 296 then
                      5
                    else
                      if i < 297 then
                        6
                      else
                        3
                  else
                    if i < 299 then
                      5
                    else
                      if i < 300 then
                        7
                      else
                        7
                else
                  if i < 304 then
                    if i < 302 then
                      8
                    else
                      if i < 303 then
                        9
                      else
                        0
                  else
                    if i < 306 then
                      if i < 305 then
                        8
                      else
                        0
                    else
                      if i < 307 then
                        6
                      else
                        4
        else
          if i < 359 then
            if i < 333 then
              if i < 320 then
                if i < 314 then
                  if i < 311 then
                    if i < 309 then
                      0
                    else
                      if i < 310 then
                        5
                      else
                        1
                  else
                    if i < 312 then
                      4
                    else
                      if i < 313 then
                        3
                      else
                        3
                else
                  if i < 317 then
                    if i < 315 then
                      1
                    else
                      if i < 316 then
                        7
                      else
                        1
                  else
                    if i < 318 then
                      8
                    else
                      if i < 319 then
                        3
                      else
                        6
              else
                if i < 326 then
                  if i < 323 then
                    if i < 321 then
                      6
                    else
                      if i < 322 then
                        2
                      else
                        6
                  else
                    if i < 324 then
                      7
                    else
                      if i < 325 then
                        7
                      else
                        2
                else
                  if i < 329 then
                    if i < 327 then
                      6
                    else
                      if i < 328 then
                        3
                      else
                        3
                  else
                    if i < 331 then
                      if i < 330 then
                        2
                      else
                        1
                    else
                      if i < 332 then
                        1
                      else
                        6
            else
              if i < 346 then
                if i < 339 then
                  if i < 336 then
                    if i < 334 then
                      3
                    else
                      if i < 335 then
                        5
                      else
                        8
                  else
                    if i < 337 then
                      5
                    else
                      if i < 338 then
                        0
                      else
                        4
                else
                  if i < 342 then
                    if i < 340 then
                      1
                    else
                      if i < 341 then
                        5
                      else
                        2
                  else
                    if i < 344 then
                      if i < 343 then
                        5
                      else
                        0
                    else
                      if i < 345 then
                        5
                      else
                        7
              else
                if i < 352 then
                  if i < 349 then
                    if i < 347 then
                      1
                    else
                      if i < 348 then
                        5
                      else
                        0
                  else
                    if i < 350 then
                      6
                    else
                      if i < 351 then
                        5
                      else
                        1
                else
                  if i < 355 then
                    if i < 353 then
                      0
                    else
                      if i < 354 then
                        7
                      else
                        2
                  else
                    if i < 357 then
                      if i < 356 then
                        3
                      else
                        2
                    else
                      if i < 358 then
                        8
                      else
                        7
          else
            if i < 385 then
              if i < 372 then
                if i < 365 then
                  if i < 362 then
                    if i < 360 then
                      3
                    else
                      if i < 361 then
                        3
                      else
                        6
                  else
                    if i < 363 then
                      3
                    else
                      if i < 364 then
                        0
                      else
                        4
                else
                  if i < 368 then
                    if i < 366 then
                      0
                    else
                      if i < 367 then
                        1
                      else
                        3
                  else
                    if i < 370 then
                      if i < 369 then
                        3
                      else
                        8
                    else
                      if i < 371 then
                        5
                      else
                        6
              else
                if i < 378 then
                  if i < 375 then
                    if i < 373 then
                      1
                    else
                      if i < 374 then
                        7
                      else
                        9
                  else
                    if i < 376 then
                      5
                    else
                      if i < 377 then
                        0
                      else
                        6
                else
                  if i < 381 then
                    if i < 379 then
                      1
                    else
                      if i < 380 then
                        3
                      else
                        1
                  else
                    if i < 383 then
                      if i < 382 then
                        9
                      else
                        9
                    else
                      if i < 384 then
                        7
                      else
                        9
            else
              if i < 398 then
                if i < 391 then
                  if i < 388 then
                    if i < 386 then
                      1
                    else
                      if i < 387 then
                        6
                      else
                        7
                  else
                    if i < 389 then
                      3
                    else
                      if i < 390 then
                        6
                      else
                        9
                else
                  if i < 394 then
                    if i < 392 then
                      4
                    else
                      if i < 393 then
                        8
                      else
                        4
                  else
                    if i < 396 then
                      if i < 395 then
                        6
                      else
                        8
                    else
                      if i < 397 then
                        1
                      else
                        6
              else
                if i < 404 then
                  if i < 401 then
                    if i < 399 then
                      7
                    else
                      if i < 400 then
                        4
                      else
                        6
                  else
                    if i < 402 then
                      4
                    else
                      if i < 403 then
                        3
                      else
                        5
                else
                  if i < 407 then
                    if i < 405 then
                      7
                    else
                      if i < 406 then
                        0
                      else
                        2
                  else
                    if i < 409 then
                      if i < 408 then
                        1
                      else
                        8
                    else
                      if i < 410 then
                        2
                      else
                        5
    else
      if i < 616 then
        if i < 513 then
          if i < 462 then
            if i < 436 then
              if i < 423 then
                if i < 417 then
                  if i < 414 then
                    if i < 412 then
                      2
                    else
                      if i < 413 then
                        8
                      else
                        1
                  else
                    if i < 415 then
                      2
                    else
                      if i < 416 then
                        9
                      else
                        7
                else
                  if i < 420 then
                    if i < 418 then
                      6
                    else
                      if i < 419 then
                        3
                      else
                        3
                  else
                    if i < 421 then
                      6
                    else
                      if i < 422 then
                        4
                      else
                        6
              else
                if i < 429 then
                  if i < 426 then
                    if i < 424 then
                      7
                    else
                      if i < 425 then
                        1
                      else
                        7
                  else
                    if i < 427 then
                      7
                    else
                      if i < 428 then
                        5
                      else
                        8
                else
                  if i < 432 then
                    if i < 430 then
                      4
                    else
                      if i < 431 then
                        8
                      else
                        6
                  else
                    if i < 434 then
                      if i < 433 then
                        4
                      else
                        7
                    else
                      if i < 435 then
                        6
                      else
                        1
            else
              if i < 449 then
                if i < 442 then
                  if i < 439 then
                    if i < 437 then
                      9
                    else
                      if i < 438 then
                        7
                      else
                        9
                  else
                    if i < 440 then
                      9
                    else
                      if i < 441 then
                        0
                      else
                        3
                else
                  if i < 445 then
                    if i < 443 then
                      1
                    else
                      if i < 444 then
                        5
                      else
                        1
                  else
                    if i < 447 then
                      if i < 446 then
                        6
                      else
                        8
                    else
                      if i < 448 then
                        7
                      else
                        2
              else
                if i < 455 then
                  if i < 452 then
                    if i < 450 then
                      6
                    else
                      if i < 451 then
                        5
                      else
                        8
                  else
                    if i < 453 then
                      2
                    else
                      if i < 454 then
                        3
                      else
                        1
                else
                  if i < 458 then
                    if i < 456 then
                      9
                    else
                      if i < 457 then
                        3
                      else
                        0
                  else
                    if i < 460 then
                      if i < 459 then
                        3
                      else
                        7
                    else
                      if i < 461 then
                        4
                      else
                        2
          else
            if i < 487 then
              if i < 474 then
                if i < 468 then
                  if i < 465 then
                    if i < 463 then
                      6
                    else
                      if i < 464 then
                        9
                      else
                        2
                  else
                    if i < 466 then
                      2
                    else
                      if i < 467 then
                        2
                      else
                        8
                else
                  if i < 471 then
                    if i < 469 then
                      1
                    else
                      if i < 470 then
                        1
                      else
                        4
                  else
                    if i < 472 then
                      6
                    else
                      if i < 473 then
                        1
                      else
                        5
              else
                if i < 480 then
                  if i < 477 then
                    if i < 475 then
                      0
                    else
                      if i < 476 then
                        6
                      else
                        5
                  else
                    if i < 478 then
                      0
                    else
                      if i < 479 then
                        5
                      else
                        2
                else
                  if i < 483 then
                    if i < 481 then
                      6
                    else
                      if i < 482 then
                        1
                      else
                        4
                  else
                    if i < 485 then
                      if i < 484 then
                        1
                      else
                        5
                    else
                      if i < 486 then
                        7
                      else
                        4
            else
              if i < 500 then
                if i < 493 then
                  if i < 490 then
                    if i < 488 then
                      4
                    else
                      if i < 489 then
                        6
                      else
                        0
                  else
                    if i < 491 then
                      1
                    else
                      if i < 492 then
                        2
                      else
                        3
                else
                  if i < 496 then
                    if i < 494 then
                      4
                    else
                      if i < 495 then
                        7
                      else
                        1
                  else
                    if i < 498 then
                      if i < 497 then
                        7
                      else
                        8
                    else
                      if i < 499 then
                        5
                      else
                        2
              else
                if i < 506 then
                  if i < 503 then
                    if i < 501 then
                      6
                    else
                      if i < 502 then
                        6
                      else
                        3
                  else
                    if i < 504 then
                      8
                    else
                      if i < 505 then
                        2
                      else
                        6
                else
                  if i < 509 then
                    if i < 507 then
                      1
                    else
                      if i < 508 then
                        4
                      else
                        3
                  else
                    if i < 511 then
                      if i < 510 then
                        3
                      else
                        0
                    else
                      if i < 512 then
                        5
                      else
                        0
        else
          if i < 564 then
            if i < 538 then
              if i < 525 then
                if i < 519 then
                  if i < 516 then
                    if i < 514 then
                      5
                    else
                      if i < 515 then
                        6
                      else
                        0
                  else
                    if i < 517 then
                      9
                    else
                      if i < 518 then
                        0
                      else
                        9
                else
                  if i < 522 then
                    if i < 520 then
                      7
                    else
                      if i < 521 then
                        7
                      else
                        8
                  else
                    if i < 523 then
                      5
                    else
                      if i < 524 then
                        3
                      else
                        6
              else
                if i < 531 then
                  if i < 528 then
                    if i < 526 then
                      4
                    else
                      if i < 527 then
                        3
                      else
                        1
                  else
                    if i < 529 then
                      6
                    else
                      if i < 530 then
                        9
                      else
                        4
                else
                  if i < 534 then
                    if i < 532 then
                      2
                    else
                      if i < 533 then
                        4
                      else
                        5
                  else
                    if i < 536 then
                      if i < 535 then
                        1
                      else
                        9
                    else
                      if i < 537 then
                        9
                      else
                        7
            else
              if i < 551 then
                if i < 544 then
                  if i < 541 then
                    if i < 539 then
                      1
                    else
                      if i < 540 then
                        3
                      else
                        9
                  else
                    if i < 542 then
                      1
                    else
                      if i < 543 then
                        7
                      else
                        7
                else
                  if i < 547 then
                    if i < 545 then
                      9
                    else
                      if i < 546 then
                        4
                      else
                        8
                  else
                    if i < 549 then
                      if i < 548 then
                        4
                      else
                        8
                    else
                      if i < 550 then
                        2
                      else
                        1
              else
                if i < 557 then
                  if i < 554 then
                    if i < 552 then
                      0
                    else
                      if i < 553 then
                        9
                      else
                        8
                  else
                    if i < 555 then
                      7
                    else
                      if i < 556 then
                        8
                      else
                        5
                else
                  if i < 560 then
                    if i < 558 then
                      0
                    else
                      if i < 559 then
                        8
                      else
                        5
                  else
                    if i < 562 then
                      if i < 561 then
                        3
                      else
                        6
                    else
                      if i < 563 then
                        5
                      else
                        0
          else
            if i < 590 then
              if i < 577 then
                if i < 570 then
                  if i < 567 then
                    if i < 565 then
                      0
                    else
                      if i < 566 then
                        3
                      else
                        0
                  else
                    if i < 568 then
                      6
                    else
                      if i < 569 then
                        3
                      else
                        3
                else
                  if i < 573 then
                    if i < 571 then
                      8
                    else
                      if i < 572 then
                        3
                      else
                        6
                  else
                    if i < 575 then
                      if i < 574 then
                        5
                      else
                        5
                    else
                      if i < 576 then
                        8
                      else
                        8
              else
                if i < 583 then
                  if i < 580 then
                    if i < 578 then
                      5
                    else
                      if i < 579 then
                        0
                      else
                        4
                  else
                    if i < 581 then
                      7
                    else
                      if i < 582 then
                        2
                      else
                        0
                else
                  if i < 586 then
                    if i < 584 then
                      3
                    else
                      if i < 585 then
                        0
                      else
                        6
                  else
                    if i < 588 then
                      if i < 587 then
                        8
                      else
                        7
                    else
                      if i < 589 then
                        2
                      else
                        4
            else
              if i < 603 then
                if i < 596 then
                  if i < 593 then
                    if i < 591 then
                      6
                    else
                      if i < 592 then
                        8
                      else
                        7
                  else
                    if i < 594 then
                      2
                    else
                      if i < 595 then
                        1
                      else
                        9
                else
                  if i < 599 then
                    if i < 597 then
                      6
                    else
                      if i < 598 then
                        9
                      else
                        4
                  else
                    if i < 601 then
                      if i < 600 then
                        8
                      else
                        3
                    else
                      if i < 602 then
                        7
                      else
                        1
              else
                if i < 609 then
                  if i < 606 then
                    if i < 604 then
                      3
                    else
                      if i < 605 then
                        1
                      else
                        3
                  else
                    if i < 607 then
                      9
                    else
                      if i < 608 then
                        1
                      else
                        1
                else
                  if i < 612 then
                    if i < 610 then
                      0
                    else
                      if i < 611 then
                        4
                      else
                        1
                  else
                    if i < 614 then
                      if i < 613 then
                        7
                      else
                        7
                    else
                      if i < 615 then
                        4
                      else
                        6
      else
        if i < 719 then
          if i < 667 then
            if i < 641 then
              if i < 628 then
                if i < 622 then
                  if i < 619 then
                    if i < 617 then
                      1
                    else
                      if i < 618 then
                        9
                      else
                        5
                  else
                    if i < 620 then
                      0
                    else
                      if i < 621 then
                        2
                      else
                        8
                else
                  if i < 625 then
                    if i < 623 then
                      6
                    else
                      if i < 624 then
                        9
                      else
                        1
                  else
                    if i < 626 then
                      2
                    else
                      if i < 627 then
                        7
                      else
                        1
              else
                if i < 634 then
                  if i < 631 then
                    if i < 629 then
                      9
                    else
                      if i < 630 then
                        7
                      else
                        2
                  else
                    if i < 632 then
                      6
                    else
                      if i < 633 then
                        8
                      else
                        0
                else
                  if i < 637 then
                    if i < 635 then
                      7
                    else
                      if i < 636 then
                        7
                      else
                        0
                  else
                    if i < 639 then
                      if i < 638 then
                        0
                      else
                        3
                    else
                      if i < 640 then
                        7
                      else
                        0
            else
              if i < 654 then
                if i < 647 then
                  if i < 644 then
                    if i < 642 then
                      8
                    else
                      if i < 643 then
                        9
                      else
                        4
                  else
                    if i < 645 then
                      8
                    else
                      if i < 646 then
                        3
                      else
                        2
                else
                  if i < 650 then
                    if i < 648 then
                      5
                    else
                      if i < 649 then
                        5
                      else
                        6
                  else
                    if i < 652 then
                      if i < 651 then
                        3
                      else
                        8
                    else
                      if i < 653 then
                        0
                      else
                        9
              else
                if i < 660 then
                  if i < 657 then
                    if i < 655 then
                      1
                    else
                      if i < 656 then
                        1
                      else
                        6
                  else
                    if i < 658 then
                      4
                    else
                      if i < 659 then
                        2
                      else
                        5
                else
                  if i < 663 then
                    if i < 661 then
                      4
                    else
                      if i < 662 then
                        9
                      else
                        1
                  else
                    if i < 665 then
                      if i < 664 then
                        1
                      else
                        0
                    else
                      if i < 666 then
                        3
                      else
                        8
          else
            if i < 693 then
              if i < 680 then
                if i < 673 then
                  if i < 670 then
                    if i < 668 then
                      4
                    else
                      if i < 669 then
                        6
                      else
                        7
                  else
                    if i < 671 then
                      0
                    else
                      if i < 672 then
                        6
                      else
                        1
                else
                  if i < 676 then
                    if i < 674 then
                      1
                    else
                      if i < 675 then
                        0
                      else
                        8
                  else
                    if i < 678 then
                      if i < 677 then
                        2
                      else
                        1
                    else
                      if i < 679 then
                        6
                      else
                        4
              else
                if i < 686 then
                  if i < 683 then
                    if i < 681 then
                      8
                    else
                      if i < 682 then
                        2
                      else
                        0
                  else
                    if i < 684 then
                      0
                    else
                      if i < 685 then
                        6
                      else
                        8
                else
                  if i < 689 then
                    if i < 687 then
                      6
                    else
                      if i < 688 then
                        3
                      else
                        2
                  else
                    if i < 691 then
                      if i < 690 then
                        5
                      else
                        8
                    else
                      if i < 692 then
                        6
                      else
                        5
            else
              if i < 706 then
                if i < 699 then
                  if i < 696 then
                    if i < 694 then
                      5
                    else
                      if i < 695 then
                        0
                      else
                        4
                  else
                    if i < 697 then
                      7
                    else
                      if i < 698 then
                        2
                      else
                        6
                else
                  if i < 702 then
                    if i < 700 then
                      6
                    else
                      if i < 701 then
                        4
                      else
                        6
                  else
                    if i < 704 then
                      if i < 703 then
                        9
                      else
                        5
                    else
                      if i < 705 then
                        8
                      else
                        9
              else
                if i < 712 then
                  if i < 709 then
                    if i < 707 then
                      7
                    else
                      if i < 708 then
                        2
                      else
                        1
                  else
                    if i < 710 then
                      7
                    else
                      if i < 711 then
                        5
                      else
                        8
                else
                  if i < 715 then
                    if i < 713 then
                      1
                    else
                      if i < 714 then
                        5
                      else
                        2
                  else
                    if i < 717 then
                      if i < 716 then
                        8
                      else
                        1
                    else
                      if i < 718 then
                        1
                      else
                        1
        else
          if i < 770 then
            if i < 744 then
              if i < 731 then
                if i < 725 then
                  if i < 722 then
                    if i < 720 then
                      7
                    else
                      if i < 721 then
                        1
                      else
                        9
                  else
                    if i < 723 then
                      0
                    else
                      if i < 724 then
                        5
                      else
                        1
                else
                  if i < 728 then
                    if i < 726 then
                      6
                    else
                      if i < 727 then
                        4
                      else
                        2
                  else
                    if i < 729 then
                      6
                    else
                      if i < 730 then
                        2
                      else
                        1
              else
                if i < 737 then
                  if i < 734 then
                    if i < 732 then
                      4
                    else
                      if i < 733 then
                        9
                      else
                        6
                  else
                    if i < 735 then
                      0
                    else
                      if i < 736 then
                        3
                      else
                        2
                else
                  if i < 740 then
                    if i < 738 then
                      6
                    else
                      if i < 739 then
                        0
                      else
                        6
                  else
                    if i < 742 then
                      if i < 741 then
                        8
                      else
                        4
                    else
                      if i < 743 then
                        9
                      else
                        4
            else
              if i < 757 then
                if i < 750 then
                  if i < 747 then
                    if i < 745 then
                      9
                    else
                      if i < 746 then
                        5
                      else
                        4
                  else
                    if i < 748 then
                      1
                    else
                      if i < 749 then
                        3
                      else
                        4
                else
                  if i < 753 then
                    if i < 751 then
                      0
                    else
                      if i < 752 then
                        4
                      else
                        0
                  else
                    if i < 755 then
                      if i < 754 then
                        0
                      else
                        0
                    else
                      if i < 756 then
                        7
                      else
                        6
              else
                if i < 763 then
                  if i < 760 then
                    if i < 758 then
                      7
                    else
                      if i < 759 then
                        3
                      else
                        1
                  else
                    if i < 761 then
                      7
                    else
                      if i < 762 then
                        5
                      else
                        5
                else
                  if i < 766 then
                    if i < 764 then
                      3
                    else
                      if i < 765 then
                        6
                      else
                        6
                  else
                    if i < 768 then
                      if i < 767 then
                        3
                      else
                        1
                    else
                      if i < 769 then
                        2
                      else
                        5
          else
            if i < 796 then
              if i < 783 then
                if i < 776 then
                  if i < 773 then
                    if i < 771 then
                      7
                    else
                      if i < 772 then
                        9
                      else
                        7
                  else
                    if i < 774 then
                      1
                    else
                      if i < 775 then
                        5
                      else
                        9
                else
                  if i < 779 then
                    if i < 777 then
                      6
                    else
                      if i < 778 then
                        6
                      else
                        1
                  else
                    if i < 781 then
                      if i < 780 then
                        4
                      else
                        8
                    else
                      if i < 782 then
                        3
                      else
                        5
              else
                if i < 789 then
                  if i < 786 then
                    if i < 784 then
                      5
                    else
                      if i < 785 then
                        8
                      else
                        1
                  else
                    if i < 787 then
                      5
                    else
                      if i < 788 then
                        6
                      else
                        4
                else
                  if i < 792 then
                    if i < 790 then
                      3
                    else
                      if i < 791 then
                        5
                      else
                        8
                  else
                    if i < 794 then
                      if i < 793 then
                        6
                      else
                        5
                    else
                      if i < 795 then
                        0
                      else
                        7
            else
              if i < 809 then
                if i < 802 then
                  if i < 799 then
                    if i < 797 then
                      7
                    else
                      if i < 798 then
                        2
                      else
                        5
                  else
                    if i < 800 then
                      3
                    else
                      if i < 801 then
                        9
                      else
                        8
                else
                  if i < 805 then
                    if i < 803 then
                      3
                    else
                      if i < 804 then
                        7
                      else
                        6
                  else
                    if i < 807 then
                      if i < 806 then
                        7
                      else
                        4
                    else
                      if i < 808 then
                        4
                      else
                        9
              else
                if i < 815 then
                  if i < 812 then
                    if i < 810 then
                      4
                    else
                      if i < 811 then
                        3
                      else
                        2
                  else
                    if i < 813 then
                      6
                    else
                      if i < 814 then
                        3
                      else
                        4
                else
                  if i < 818 then
                    if i < 816 then
                      1
                    else
                      if i < 817 then
                        0
                      else
                        0
                  else
                    if i < 820 then
                      if i < 819 then
                        2
                      else
                        9
                    else
                      if i < 821 then
                        5
                      else
                        1
  else 0


private theorem source_digits_bounded : ∀ i : Fin 821,
    sourceDigits i.val≤9 := by decide +kernel

private theorem target_digits_bounded : ∀ i : Fin 822,
    targetDigits i.val≤9 := by decide +kernel

theorem source_canonical : Canonical (row 489).n sourceDigits 821 := by
  refine ⟨by decide,?_,by decide +kernel,by decide +kernel⟩
  intro i hi
  exact source_digits_bounded ⟨i,hi⟩

theorem target_canonical : Canonical (row 490).n targetDigits 822 := by
  refine ⟨by decide,?_,by decide +kernel,by decide +kernel⟩
  intro i hi
  exact target_digits_bounded ⟨i,hi⟩

def sourceColumns : Nat → Nat := columnSum sourceDigits 821
def targetColumns : Nat → Nat := columnSum targetDigits 822

theorem source_coordinates :
    (sourceColumns 0,sourceColumns 1)=(14,18) ∧
    (sourceColumns 255,sourceColumns 254,sourceColumns 253,sourceColumns 252)=
      (13,9,15,12) ∧
    (sourceColumns 258,sourceColumns 259,sourceColumns 260,sourceColumns 261)=
      (5,6,2,15) := by
  decide +kernel

theorem target_coordinates :
    (targetColumns 0,targetColumns 1)=(5,14) ∧
    (targetColumns 256,targetColumns 255,targetColumns 254,targetColumns 253)=
      (4,4,6,9) ∧
    (targetColumns 258,targetColumns 259,targetColumns 260,targetColumns 261)=
      (5,11,8,8) := by
  decide +kernel

theorem terminal_rows :
    (row 489).width=821 ∧ (row 489).gap=(256,258) ∧
    (row 490).width=822 ∧ (row 490).gap=(257,258) ∧
    numericCarry (row 489) (row 490) 821=1 := by
  decide +kernel

#print axioms source_canonical
#print axioms target_canonical
#print axioms source_coordinates
#print axioms target_coordinates
#print axioms terminal_rows
end X07AdaptiveZeros.CoupledRegularR304
