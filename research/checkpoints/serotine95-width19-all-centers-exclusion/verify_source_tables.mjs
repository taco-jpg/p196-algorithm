import {readFileSync} from "node:fs";

function verifyTables(source) {
  const centers=[0,2,4,6,8,10,12,14,18];
  const rows=[];
  for(let k=0;k<=9;k++){
    const start=source.indexOf("private def row"+k+" ");
    const finish=source.indexOf("\n\n",start);
    const block=source.slice(start,finish);
    const begin=block.indexOf("  (")+3;
    const end=block.indexOf(" : List (List Nat)");
    rows.push(JSON.parse(block.slice(begin,end)));
  }
  const checks=[];
  const check=(label,pass)=>{checks.push({label,pass:!!pass});};
  const carry=(q,i)=>{let c=0;for(let j=0;j<i;j++)c=Math.floor((q[j]+c)/10);return c;};
  for(let c=0;c<centers.length;c++){
    const q0=rows[0][c];
    check("initial width center"+centers[c],q0.length===19);
    check("initial prefix center"+centers[c],JSON.stringify(q0.slice(0,9))==="[7,4,9,9,9,1,9,9,9]");
    check("initial center"+centers[c],q0[9]===centers[c]);
    check("initial admissibility center"+centers[c],q0[0]>0&&q0.every((x,i)=>x<=18&&x===q0[18-i])&&q0[9]%2===0);
    for(let k=0;k<9;k++){
      const q=rows[k][c],r=rows[k+1][c],L=q.length,C=carry(q,L),N=L+(C===0?0:1);
      const digit=i=>i<L?(q[i]+carry(q,i))%10:C;
      check("next width center"+centers[c]+" time"+k,r.length===N);
      check("all next coefficients center"+centers[c]+" time"+k,r.every((v,i)=>v===digit(i)+digit(N-1-i)));
    }
    const t=rows[9][c];
    check("terminal witness center"+centers[c],t.length===22&&(t[4]===15||t[4]===18||t[9]===10));
  }
  if(checks.some(x=>!x.pass))throw Error(JSON.stringify(checks.filter(x=>!x.pass)));
  return {checks,passed:checks.length,failed:0,finite_cases:centers.length,transitions:centers.length*9,coefficients:rows.slice(1).reduce((n,rs)=>n+rs.reduce((m,r)=>m+r.length,0),0)};
}

const source=readFileSync(new URL("./sources/OuterElevenNineOtherCentersWidthNineteenExclusion.lean.txt",import.meta.url),"utf8");
console.log(JSON.stringify(verifyTables(source),null,2));
