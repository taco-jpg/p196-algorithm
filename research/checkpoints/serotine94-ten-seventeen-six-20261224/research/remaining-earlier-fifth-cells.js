const groups = [
  {
    "name": "6313",
    "prefixA": [
      6,
      3,
      13
    ],
    "prefixB": [
      12,
      7,
      7
    ],
    "lowA3": 1,
    "lowB3": 0,
    "rows": [
      [
        10,
        1,
        8,
        0
      ],
      [
        14,
        10,
        8,
        1
      ],
      [
        10,
        2,
        9,
        1
      ],
      [
        15,
        11,
        9,
        0
      ]
    ]
  },
  {
    "name": "6318",
    "prefixA": [
      6,
      3,
      18
    ],
    "prefixB": [
      12,
      7,
      16
    ],
    "lowA3": 1,
    "lowB3": 1,
    "rows": [
      [
        0,
        1,
        8,
        0
      ],
      [
        4,
        10,
        8,
        1
      ],
      [
        0,
        2,
        9,
        1
      ],
      [
        5,
        11,
        9,
        0
      ]
    ]
  },
  {
    "name": "683",
    "prefixA": [
      6,
      8,
      3
    ],
    "prefixB": [
      12,
      16,
      7
    ],
    "lowA3": 0,
    "lowB3": 0,
    "rows": [
      [
        10,
        1,
        8,
        1
      ],
      [
        15,
        10,
        8,
        0
      ],
      [
        11,
        2,
        9,
        0
      ],
      [
        15,
        11,
        9,
        1
      ]
    ]
  },
  {
    "name": "688",
    "prefixA": [
      6,
      8,
      8
    ],
    "prefixB": [
      12,
      16,
      16
    ],
    "lowA3": 0,
    "lowB3": 1,
    "rows": [
      [
        0,
        1,
        8,
        1
      ],
      [
        5,
        10,
        8,
        0
      ],
      [
        1,
        2,
        9,
        0
      ],
      [
        5,
        11,
        9,
        1
      ]
    ]
  }
];
const cells=[];
for(const g of groups)for(const [a3,b3,c3,ah4] of g.rows)for(let a4=0;a4<=18;a4++)for(let u=0;u<=1;u++)for(let s=0;s<=1;s++){
  if(Math.floor((a4+u)/10)!==ah4)continue;
  const al4=Math.floor((a3+g.lowA3)/10),bl4=Math.floor((b3+g.lowB3)/10);
  const b4=(a4+al4)%10+(a4+u)%10,bh4=Math.floor((b4+s)/10),c4=(b4+bl4)%10+(b3+bh4)%10;
  if(!(c3===8?[0,2,4]:[4,6,7,8,9]).includes(c4))continue;
  cells.push({head:g.name,a3,b3,c3,ah4,a4,b4,c4,ah5:u,bh4,bh5:s,al4,bl4});
}
console.log(JSON.stringify({status:"COMPUTATIONAL_NECESSARY_LOCAL_CELLS_ONLY",groups,cells},null,2));
