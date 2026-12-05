import Mathlib.Data.Nat.Basic

/-! Integer bounds for the harmonic recurrence at the two multiplier budgets in Q1.
The binary search keeps each lookup small during kernel reduction. -/

namespace FordLuca

def chainData256 (i : ℕ) : ℕ :=
  if i < 513 then
    if i < 256 then
      if i < 128 then
        if i < 64 then
          if i < 32 then
            if i < 16 then
              if i < 8 then
                if i < 4 then
                  if i < 1 then 0 else if i < 2 then 16777217 else if i < 3 then 33554435 else 39146841
                else
                  if i < 5 then 55924060 else if i < 6 then 59279504 else if i < 7 then 67668113 else 70064859
              else
                if i < 12 then
                  if i < 9 then 86842079 else if i < 10 then 88706215 else if i < 11 then 93739381 else 95264583
                else
                  if i < 13 then 106449396 else if i < 14 then 107739952 else if i < 15 then 111335071 else 112453553
            else
              if i < 24 then
                if i < 20 then
                  if i < 17 then 129230774 else if i < 18 then 130217670 else if i < 19 then 133945942 else 134828954
                else
                  if i < 21 then 141539842 else if i < 22 then 142338758 else if i < 23 then 144626561 else 145356006
              else
                if i < 28 then
                  if i < 25 then 159337022 else if i < 26 then 160008111 else if i < 27 then 161943945 else 162565324
                else
                  if i < 29 then 167358816 else if i < 30 then 167937341 else if i < 31 then 170733546 else 171274747
          else
            if i < 48 then
              if i < 40 then
                if i < 36 then
                  if i < 33 then 188051969 else if i < 34 then 188560370 else if i < 35 then 190040714 else 190520064
                else
                  if i < 37 then 196578505 else if i < 38 then 197031944 else if i < 39 then 198356462 else 198786648
              else
                if i < 44 then
                  if i < 41 then 207175260 else if i < 42 then 207584461 else if i < 43 then 209581750 else 209971918
                else
                  if i < 45 then 213022322 else if i < 46 then 213395150 else if i < 47 then 214489319 else 214846282
            else
              if i < 56 then
                if i < 52 then
                  if i < 49 then 231623503 else if i < 50 then 231965896 else if i < 51 then 233308074 else 233637040
                else
                  if i < 53 then 236218152 else if i < 54 then 236534704 else if i < 55 then 238088153 else 238393194
              else
                if i < 60 then
                  if i < 57 then 244385059 else if i < 58 then 244679397 else if i < 59 then 245547185 else 245831545
                else
                  if i < 61 then 250864715 else if i < 62 then 251139752 else if i < 63 then 251951554 else 252217860
        else
          if i < 96 then
            if i < 80 then
              if i < 72 then
                if i < 68 then
                  if i < 65 then 268995082 else if i < 66 then 269253194 else if i < 67 then 270524197 else 270774604
                else
                  if i < 69 then 272748396 else if i < 70 then 272991545 else if i < 71 then 274189919 else 274426218
              else
                if i < 76 then
                  if i < 73 then 283280863 else if i < 74 then 283510688 else if i < 75 then 284190848 else 284414545
                else
                  if i < 77 then 286180569 else if i < 78 then 286398455 else if i < 79 then 287473918 else 287686288
            else
              if i < 88 then
                if i < 84 then
                  if i < 81 then 297752623 else if i < 82 then 297959750 else if i < 83 then 298573552 else 298775688
                else
                  if i < 85 then 302370809 else if i < 86 then 302568189 else if i < 87 then 303153441 else 303346283
              else
                if i < 92 then
                  if i < 89 then 307159289 else if i < 90 then 307347798 else if i < 91 then 308652693 else 308837059
                else
                  if i < 93 then 310295950 else if i < 94 then 310476351 else if i < 95 then 311011797 else 311188400
          else
            if i < 112 then
              if i < 104 then
                if i < 100 then
                  if i < 97 then 330761823 else if i < 98 then 330934784 else if i < 99 then 331619571 else 331789038
                else
                  if i < 101 then 333970078 else if i < 102 then 334136190 else if i < 103 then 334958604 else 335121490
              else
                if i < 108 then
                  if i < 105 then 338347882 else if i < 106 then 338507666 else if i < 107 then 338982494 else 339139291
                else
                  if i < 109 then 342090841 else if i < 110 then 342244761 else if i < 111 then 343007364 else 343158511
            else
              if i < 120 then
                if i < 116 then
                  if i < 113 then 350348747 else if i < 114 then 350497218 else if i < 115 then 351233063 else 351378952
                else
                  if i < 117 then 352536003 else if i < 118 then 352679399 else if i < 119 then 353105939 else 353246925
              else
                if i < 124 then
                  if i < 121 then 361076299 else if i < 122 then 361214954 else if i < 123 then 361627511 else 361763912
                else
                  if i < 125 then 362846315 else if i < 126 then 362980533 else if i < 127 then 363912603 else 364044708
      else
        if i < 192 then
          if i < 160 then
            if i < 144 then
              if i < 136 then
                if i < 132 then
                  if i < 129 then 380821931 else if i < 130 then 380951987 else if i < 131 then 381597266 else 381725337
                else
                  if i < 133 then 384013141 else if i < 134 then 384139286 else if i < 135 then 384514898 else 384639174
              else
                if i < 140 then
                  if i < 137 then 387106414 else if i < 138 then 387228876 else if i < 139 then 387836749 else 387957449
                else
                  if i < 141 then 390114524 else if i < 142 then 390233512 else if i < 143 then 390587962 else 390705286
            else
              if i < 152 then
                if i < 148 then
                  if i < 145 then 402822168 else if i < 146 then 402937873 else if i < 147 then 403282612 else 403396743
                else
                  if i < 149 then 404303622 else if i < 150 then 404416221 else if i < 151 then 405199159 else 405310267
              else
                if i < 156 then
                  if i < 153 then 407517797 else if i < 154 then 407627453 else if i < 155 then 408172168 else 408280409
                else
                  if i < 157 then 410216245 else if i < 158 then 410323107 else if i < 159 then 410641662 else 410747180
          else
            if i < 176 then
              if i < 168 then
                if i < 164 then
                  if i < 161 then 422491236 else if i < 162 then 422595443 else if i < 163 then 423216825 else 423319753
                else
                  if i < 165 then 424138156 else if i < 166 then 424239837 else if i < 167 then 424543041 else 424643504
              else
                if i < 172 then
                  if i < 169 then 430235913 else if i < 170 then 430335187 else if i < 171 then 430828636 else 430926749
                else
                  if i < 173 then 431707085 else if i < 174 then 431804064 else if i < 175 then 432286168 else 432382038
            else
              if i < 184 then
                if i < 180 then
                  if i < 177 then 436957647 else if i < 178 then 437052434 else if i < 179 then 437335199 else 437428927
                else
                  if i < 181 then 440318338 else if i < 182 then 440411030 else if i < 183 then 440871944 else 440963623
              else
                if i < 188 then
                  if i < 185 then 442787236 else if i < 186 then 442877924 else if i < 187 then 443328926 else 443418644
                else
                  if i < 189 then 444132571 else if i < 190 then 444221340 else if i < 191 then 444662848 else 444750687
        else
          if i < 224 then
            if i < 208 then
              if i < 200 then
                if i < 196 then
                  if i < 193 then 467120313 else if i < 194 then 467207242 else if i < 195 then 467466685 else 467552723
                else
                  if i < 197 then 468665502 else if i < 198 then 468750666 else if i < 199 then 469343801 else 469428109
              else
                if i < 204 then
                  if i < 201 then 472615784 else if i < 202 then 472699253 else if i < 203 then 472948421 else 473031068
                else
                  if i < 205 then 474511414 else if i < 206 then 474593255 else if i < 207 then 474837584 else 474918634
            else
              if i < 216 then
                if i < 212 then
                  if i < 209 then 478790303 else if i < 210 then 478870577 else if i < 211 then 479589601 else 479669114
                else
                  if i < 213 then 480302218 else if i < 214 then 480380985 else if i < 215 then 480616181 else 480694215
              else
                if i < 220 then
                  if i < 217 then 485587575 else if i < 218 then 485664890 else if i < 219 then 485895770 else 485972379
                else
                  if i < 221 then 487345064 else if i < 222 then 487420980 else if i < 223 then 487798847 else 487874082
          else
            if i < 240 then
              if i < 232 then
                if i < 228 then
                  if i < 225 then 496262692 else if i < 226 then 496337258 else if i < 227 then 496559966 else 496633875
                else
                  if i < 229 then 497958397 else if i < 230 then 498031660 else if i < 231 then 498396383 else 498469012
              else
                if i < 236 then
                  if i < 233 then 499915324 else if i < 234 then 499987330 else if i < 235 then 500489214 else 500560607
                else
                  if i < 237 then 501129327 else if i < 238 then 501200117 else if i < 239 then 501552582 else 501622780
            else
              if i < 248 then
                if i < 244 then
                  if i < 241 then 512807597 else if i < 242 then 512877213 else if i < 243 then 513154525 else 513223568
                else
                  if i < 245 then 513773644 else if i < 246 then 513842123 else if i < 247 then 514183126 else 514251050
              else
                if i < 252 then
                  if i < 249 then 515604053 else if i < 250 then 515671432 else if i < 251 then 516006977 else 516073819
                else
                  if i < 253 then 518137689 else if i < 254 then 518204003 else if i < 255 then 518402162 else 518467956
    else
      if i < 384 then
        if i < 320 then
          if i < 288 then
            if i < 272 then
              if i < 264 then
                if i < 260 then
                  if i < 257 then 535245179 else if i < 258 then 7361341998 else if i < 259 then 5326748716 else 4398137515
                else
                  if i < 261 then 3852533013 else if i < 262 then 3462214970 else if i < 263 then 3177686005 else 2963317890
              else
                if i < 268 then
                  if i < 265 then 2784315882 else if i < 266 then 2623091685 else if i < 267 then 2500000292 else 2380582748
                else
                  if i < 269 then 2293421216 else if i < 270 then 2204130673 else if i < 271 then 2139622308 else 2062406849
            else
              if i < 280 then
                if i < 276 then
                  if i < 273 then 2010267358 else if i < 274 then 1952540289 else if i < 275 then 1890969682 else 1833921935
                else
                  if i < 277 then 1802949707 else if i < 278 then 1767604402 else if i < 279 then 1713690809 else 1677425536
              else
                if i < 284 then
                  if i < 281 then 1652681637 else if i < 282 then 1619680879 else if i < 283 then 1586245737 else 1561121856
                else
                  if i < 285 then 1542618230 else if i < 286 then 1503092539 else if i < 287 then 1484907554 else 1467924408
          else
            if i < 304 then
              if i < 296 then
                if i < 292 then
                  if i < 289 then 1449384443 else if i < 290 then 1416765247 else if i < 291 then 1405994980 else 1375613597
                else
                  if i < 293 then 1360646306 else if i < 294 then 1342007592 else if i < 295 then 1318942583 else 1313842533
              else
                if i < 300 then
                  if i < 297 then 1297946980 else if i < 298 then 1282580102 else if i < 299 then 1273449398 else 1238123322
                else
                  if i < 301 then 1230522823 else if i < 302 then 1222917810 else if i < 303 then 1205856550 else 1194825729
            else
              if i < 312 then
                if i < 308 then
                  if i < 305 then 1188334918 else if i < 306 then 1170481054 else if i < 307 then 1164675908 else 1158035585
                else
                  if i < 309 then 1138738028 else if i < 310 then 1129980157 else if i < 311 then 1121529860 else 1114571072
              else
                if i < 316 then
                  if i < 313 then 1109827080 else if i < 314 then 1082486378 else if i < 315 then 1079381378 else 1070740748
                else
                  if i < 317 then 1066831033 else if i < 318 then 1058480561 else if i < 319 then 1055743524 else 1047406490
        else
          if i < 352 then
            if i < 336 then
              if i < 328 then
                if i < 324 then
                  if i < 321 then 1042972294 else if i < 322 then 1024380149 else if i < 323 then 1016358470 else 1012197215
                else
                  if i < 325 then 1009486198 else if i < 326 then 988276282 else if i < 327 then 986391666 else 981019588
              else
                if i < 332 then
                  if i < 329 then 976506244 else if i < 330 then 974443041 else if i < 331 then 962091438 else 957896745
                else
                  if i < 333 then 946097586 else if i < 334 then 944569496 else if i < 335 then 943005059 else 933724025
            else
              if i < 344 then
                if i < 340 then
                  if i < 337 then 932015097 else if i < 338 then 927858164 else if i < 339 then 921091964 else 918065309
                else
                  if i < 341 then 915348562 else if i < 342 then 913492977 else if i < 343 then 884984090 else 882328558
              else
                if i < 348 then
                  if i < 345 then 880473136 else if i < 346 then 878439354 else if i < 347 then 875198570 else 873375216
                else
                  if i < 349 then 864237422 else if i < 350 then 863055375 else if i < 351 then 855852561 else 853920648
          else
            if i < 368 then
              if i < 360 then
                if i < 356 then
                  if i < 353 then 851769655 else if i < 354 then 849744498 else if i < 355 then 838659387 else 837625061
                else
                  if i < 357 then 835075103 else if i < 358 then 834457368 else if i < 359 then 831295027 else 815854609
              else
                if i < 364 then
                  if i < 361 then 814689948 else if i < 362 then 813969346 else if i < 363 then 809018435 else 807193677
                else
                  if i < 365 then 803033140 else if i < 366 then 802477594 else if i < 367 then 798868376 else 797168977
            else
              if i < 376 then
                if i < 372 then
                  if i < 369 then 795999322 else if i < 370 then 794673611 else if i < 371 then 774430814 else 773433142
                else
                  if i < 373 then 772664694 else if i < 374 then 771979986 else if i < 375 then 766674489 else 764790580
              else
                if i < 380 then
                  if i < 377 then 764270892 else if i < 378 then 760385660 else if i < 379 then 758769727 else 757892535
                else
                  if i < 381 then 757103293 else if i < 382 then 751859801 else if i < 383 then 751314395 else 749280891
      else
        if i < 448 then
          if i < 416 then
            if i < 400 then
              if i < 392 then
                if i < 388 then
                  if i < 385 then 748532433 else if i < 386 then 731393343 else if i < 387 then 730897030 else 726968363
                else
                  if i < 389 then 726094999 else if i < 390 then 724233661 else if i < 391 then 723346010 else 722348005
              else
                if i < 396 then
                  if i < 393 then 721723622 else if i < 394 then 706554215 else if i < 395 then 705743987 else 704820642
                else
                  if i < 397 then 704570764 else if i < 398 then 703279433 else if i < 399 then 701180792 else 700451345
            else
              if i < 408 then
                if i < 404 then
                  if i < 401 then 698244372 else if i < 402 then 697762655 else if i < 403 then 697315260 else 687577890
                else
                  if i < 405 then 686822159 else if i < 406 then 684459037 else if i < 407 then 684190905 else 683844496
              else
                if i < 412 then
                  if i < 409 then 676155914 else if i < 410 then 675882795 else if i < 411 then 675332991 else 674462472
                else
                  if i < 413 then 674303350 else if i < 414 then 672305006 else if i < 415 then 667707397 else 667383102
          else
            if i < 432 then
              if i < 424 then
                if i < 420 then
                  if i < 417 then 666811906 else if i < 418 then 664468124 else if i < 419 then 664178858 else 663805003
                else
                  if i < 421 then 659192410 else if i < 422 then 659023899 else if i < 423 then 657625797 else 657455360
              else
                if i < 428 then
                  if i < 425 then 655786082 else if i < 426 then 655009861 else if i < 427 then 654836114 else 629626709
                else
                  if i < 429 then 629451145 else if i < 430 then 628568130 else if i < 431 then 628124168 else 627187018
            else
              if i < 440 then
                if i < 436 then
                  if i < 433 then 626917743 else if i < 434 then 626060718 else if i < 435 then 625788531 else 623554479
                else
                  if i < 437 then 623279316 else if i < 438 then 622403451 else if i < 439 then 622217938 else 616905019
              else
                if i < 444 then
                  if i < 441 then 616717431 else if i < 442 then 616293152 else if i < 443 then 616008655 else 610622646
                else
                  if i < 445 then 610239028 else if i < 446 then 609322891 else if i < 447 then 609128791 else 608153371
        else
          if i < 480 then
            if i < 464 then
              if i < 456 then
                if i < 452 then
                  if i < 449 then 607761062 else if i < 450 then 606823653 else if i < 451 then 606575614 else 606525829
                else
                  if i < 453 then 598486591 else if i < 454 then 598285512 else if i < 455 then 597830553 else 597372989
              else
                if i < 460 then
                  if i < 457 then 596298989 else if i < 458 then 596247682 else if i < 459 then 596041667 else 594643401
                else
                  if i < 461 then 594382883 else if i < 462 then 580908840 else if i < 463 then 580856246 else 580539528
            else
              if i < 472 then
                if i < 468 then
                  if i < 465 then 580114786 else if i < 466 then 579901231 else if i < 467 then 579847629 else 576782382
                else
                  if i < 469 then 576511779 else if i < 470 then 575476995 else if i < 471 then 575422346 else 574983544
              else
                if i < 476 then
                  if i < 473 then 572334510 else if i < 474 then 572279139 else if i < 475 then 572056738 else 570323089
                else
                  if i < 477 then 570098078 else if i < 478 then 570041589 else if i < 479 then 568907990 else 568451660
          else
            if i < 496 then
              if i < 488 then
                if i < 484 then
                  if i < 481 then 568394399 else if i < 482 then 567934746 else if i < 483 then 567587828 else 567529775
                else
                  if i < 485 then 551684620 else if i < 486 then 551626162 else if i < 487 then 551273984 else 550801385
              else
                if i < 492 then
                  if i < 489 then 550742101 else if i < 490 then 550444632 else if i < 491 then 550384926 else 546969344
                else
                  if i < 493 then 546788294 else if i < 494 then 546727726 else if i < 495 then 545633557 else 545572548
            else
              if i < 504 then
                if i < 500 then
                  if i < 497 then 545388855 else if i < 498 then 542366712 else if i < 499 then 542304803 else 541745562
                else
                  if i < 501 then 541683193 else if i < 502 then 541182378 else if i < 503 then 541119541 else 540804177
              else
                if i < 508 then
                  if i < 505 then 540740866 else if i < 506 then 537182059 else if i < 507 then 537118267 else 536926160
                else
                  if i < 510 then
                    if i < 509 then 536861879 else 535700377
                  else
                    if i < 511 then 535635600 else if i < 512 then 535310460 else 535245179
  else 0

end FordLuca
