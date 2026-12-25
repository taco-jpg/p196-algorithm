function searchPhysical000Controls() {
  const reverse=n=>BigInt(String(n).split("").reverse().join(""));
  const columns=n=>{const d=String(n).split("").reverse().map(Number);return d.map((x,i)=>x+d[d.length-1-i]);};
  const cases=[{name:"53_NG",head:[5,3],third:[10,11,15],clock:"010001001000",ten:[10,7]},{name:"917_G",head:[9,17],third:[2,3,11,12],clock:"110001001000",ten:[10,7]},{name:"58_NG",head:[5,8],third:[0,1,4,5],clock:"010001001000",ten:[10,16]}];
  const expected=[[1,8],[2,16],[5,13],[11,7],[2,9],[5,9],[11,9]];
  const counts={},found=[];
  function fromColumns(q) {const L=q.length,d=Array(L).fill(0);for(let i=0;i<Math.floor(L/2);i++){d[i]=Math.max(0,q[i]-9);d[L-1-i]=q[i]-d[i];}if(L%2)d[(L-1)/2]=q[(L-1)/2]/2;return BigInt(d.reverse().join(""));}
  for(let L=6;L<=9;L++)for(const c of cases){const key=L+":"+c.name;counts[key]=0;
    for(const third of c.third){
      const half=[...c.head,third];const free=Math.floor(L/2)-3;
      const extend=(p)=>{if(p.length<3+free){for(let x=0;x<=18;x++)extend([...p,x]);return;}
        for(let center=0;center<=(L%2?18:0);center+=2){
          const q=[...p,...(L%2?[center]:[]),...p.slice().reverse()];const n0=fromColumns(q);
          if(n0%3n===0n)continue;counts[key]++;
          let n=n0;const orbit=[String(n)];let ok=true;
          for(let t=0;t<12;t++){if(n===reverse(n)){ok=false;break;}
            const row=columns(n);if(t===1&&(row[0]!==c.ten[0]||row[1]!==c.ten[1])){ok=false;break;}
            if(t>=2&&t<=8&&(row[0]!==expected[t-2][0]||row[1]!==expected[t-2][1])){ok=false;break;}
            const m=n+reverse(n);if(Number(String(m).length>String(n).length)!==Number(c.clock[t])){ok=false;break;}n=m;orbit.push(String(n));
          }
          if(ok&&n===reverse(n))found.push({case:c.name,width:L,initial_columns:q,initial:String(n0),clock:c.clock,orbit});
        }
      };extend(half);
    }
  }
  return {status:"COMPUTATIONAL_INTEGER_CONTROLS_NATIVE_PENDING",scope:"Only new three predecessor head cases, widths6..9; first palindrome exactly12; original000 clock and actual heads retained; residue3 nonzero. No196 membership.",counts,found};
}
