// Source pin: aaab426de4f383290b624764ef166af89de76c98
// Input: original three-cell/source-leftRows.json, embedded verbatim values below.
const leftRows=[[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]];
function inspect57(leftRows){
const norm=(xs,c)=>{const digits=[];for(const x of xs){digits.push((x+c)%10);c=Math.floor((x+c)/10);}return[digits,c];}; const row=t=>leftRows[t%8],cut=t=>Math.floor((t+3)/4),advance=t=>t%4===0?1:0; const low=(t,j)=>{const a=row(t),c=norm(a.concat(a),0)[1];return norm(a.slice(0,j%20),c)[1];};const high=(t,j)=>{const a=row(t),b=[...a].reverse(),c=norm(b.concat(b),0)[1];return norm(a.slice(j%20).reverse(),c)[1];};const hd=(t,j)=>(row(t)[j%20]+high(t,j+1))%10;const heads=t=>t%80===25?[6,8]:t%80===26?[12,17]:t%80===27?[9,14]:t%80===45?[4,9]:[row(t)[cut(t)%20]];const next=(t,a,c)=>{if(!a.length||a.some(x=>x<0||x>18)||c<0||c>1)return null;const lo=norm(a,low(t,cut(t)))[0],hi0=norm([...a].reverse(),c);if(hi0[1]!==high(t,cut(t)))return null;const hi=hi0[0].reverse(),raw=a.map((_,i)=>lo[i]+(t%2===1?hi[i]:i===0?hd(t,cut(t)+19):hi[i-1]));if(advance(t)&&raw[0]!==row((t+1)%240)[cut(t)%20])return null;const out=raw.slice(advance(t));if(out.some(x=>x<0||x>18))return null;if(out.length&&!heads(t+1).includes(out[0]))return null;return out;};
return [57,137,217].map(t=>{let attempts=0;const accepted=[],rejected=[];for(let x=0;x<=18;x++){let s=[{p:[heads(t)[0],x],cs:[],trace:[[heads(t)[0],x]]}];for(let j=0;j<4;j++){const q=new Map;for(const z of s)for(let c=0;c<2;c++){attempts++;const p=next(t+j,z.p,c);if(p&&!q.has(p.join(",")))q.set(p.join(","),{p,cs:[...z.cs,c],trace:[...z.trace,p]});}s=[...q.values()];}if(s.length)accepted.push({x,witness:s[0]});else rejected.push(x);}return {t,heads:Array.from({length:5},(_,i)=>heads(t+i)),accepted,rejected,attempts};});
}
const results=inspect57(leftRows);
console.log(JSON.stringify(results,null,2));
/* Executed exact result:
[
  {
    "t": 57,
    "heads": [
      [
        8
      ],
      [
        16
      ],
      [
        15
      ],
      [
        11
      ],
      [
        7
      ]
    ],
    "accepted": [
      {
        "x": 2,
        "witness": {
          "p": [
            7
          ],
          "cs": [
            1,
            0,
            0,
            0
          ],
          "trace": [
            [
              8,
              2
            ],
            [
              16,
              5
            ],
            [
              15,
              12
            ],
            [
              11,
              5
            ],
            [
              7
            ]
          ]
        }
      },
      {
        "x": 7,
        "witness": {
          "p": [
            7
          ],
          "cs": [
            0,
            0,
            0,
            0
          ],
          "trace": [
            [
              8,
              7
            ],
            [
              16,
              14
            ],
            [
              15,
              12
            ],
            [
              11,
              5
            ],
            [
              7
            ]
          ]
        }
      },
      {
        "x": 9,
        "witness": {
          "p": [
            7
          ],
          "cs": [
            0,
            0,
            1,
            0
          ],
          "trace": [
            [
              8,
              9
            ],
            [
              16,
              18
            ],
            [
              15,
              16
            ],
            [
              11,
              14
            ],
            [
              7
            ]
          ]
        }
      }
    ],
    "rejected": [
      0,
      1,
      3,
      4,
      5,
      6,
      8,
      10,
      11,
      12,
      13,
      14,
      15,
      16,
      17,
      18
    ],
    "attempts": 172
  },
  {
    "t": 137,
    "heads": [
      [
        8
      ],
      [
        16
      ],
      [
        15
      ],
      [
        11
      ],
      [
        7
      ]
    ],
    "accepted": [
      {
        "x": 2,
        "witness": {
          "p": [
            7
          ],
          "cs": [
            1,
            0,
            0,
            0
          ],
          "trace": [
            [
              8,
              2
            ],
            [
              16,
              5
            ],
            [
              15,
              12
            ],
            [
              11,
              5
            ],
            [
              7
            ]
          ]
        }
      },
      {
        "x": 7,
        "witness": {
          "p": [
            7
          ],
          "cs": [
            0,
            0,
            0,
            0
          ],
          "trace": [
            [
              8,
              7
            ],
            [
              16,
              14
            ],
            [
              15,
              12
            ],
            [
              11,
              5
            ],
            [
              7
            ]
          ]
        }
      },
      {
        "x": 9,
        "witness": {
          "p": [
            7
          ],
          "cs": [
            0,
            0,
            1,
            0
          ],
          "trace": [
            [
              8,
              9
            ],
            [
              16,
              18
            ],
            [
              15,
              16
            ],
            [
              11,
              14
            ],
            [
              7
            ]
          ]
        }
      }
    ],
    "rejected": [
      0,
      1,
      3,
      4,
      5,
      6,
      8,
      10,
      11,
      12,
      13,
      14,
      15,
      16,
      17,
      18
    ],
    "attempts": 172
  },
  {
    "t": 217,
    "heads": [
      [
        8
      ],
      [
        16
      ],
      [
        15
      ],
      [
        11
      ],
      [
        7
      ]
    ],
    "accepted": [
      {
        "x": 2,
        "witness": {
          "p": [
            7
          ],
          "cs": [
            1,
            0,
            0,
            0
          ],
          "trace": [
            [
              8,
              2
            ],
            [
              16,
              5
            ],
            [
              15,
              12
            ],
            [
              11,
              5
            ],
            [
              7
            ]
          ]
        }
      },
      {
        "x": 7,
        "witness": {
          "p": [
            7
          ],
          "cs": [
            0,
            0,
            0,
            0
          ],
          "trace": [
            [
              8,
              7
            ],
            [
              16,
              14
            ],
            [
              15,
              12
            ],
            [
              11,
              5
            ],
            [
              7
            ]
          ]
        }
      },
      {
        "x": 9,
        "witness": {
          "p": [
            7
          ],
          "cs": [
            0,
            0,
            1,
            0
          ],
          "trace": [
            [
              8,
              9
            ],
            [
              16,
              18
            ],
            [
              15,
              16
            ],
            [
              11,
              14
            ],
            [
              7
            ]
          ]
        }
      }
    ],
    "rejected": [
      0,
      1,
      3,
      4,
      5,
      6,
      8,
      10,
      11,
      12,
      13,
      14,
      15,
      16,
      17,
      18
    ],
    "attempts": 172
  }
]
*/
