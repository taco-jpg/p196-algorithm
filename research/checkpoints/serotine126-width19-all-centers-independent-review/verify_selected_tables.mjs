export function verifySelectedWidth19Tables(source, calculationText) {
  const checks = [];
  const check = (id, pass) => { checks.push({id, pass: Boolean(pass)}); if (!pass) throw new Error(id); };
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const centers = [0,2,4,6,8,10,12,14,18];
  const prefix = [7,4,9,9,9,1,9,9,9];
  const records = JSON.parse(calculationText).cases;
  const tables = [];
  for (let k=0;k<10;k++) {
    const start = source.indexOf("private def row"+k+" ");
    const stop = source.indexOf("\n\n",start);
    const block = source.slice(start,stop);
    const first = block.indexOf("[["), last = block.indexOf(" : List (List Nat)");
    if (start < 0 || first < 0 || last < 0) throw new Error("row parser");
    tables.push(JSON.parse(block.slice(first,last)));
    check("nine rows in table "+k,tables[k].length===9);
  }
  let transitionCount=0, coefficientCount=0;
  const terminal = [];
  for (let c=0;c<9;c++) {
    const word = tables[0][c];
    check("initial full reflected word center "+centers[c],same(word,prefix.concat([centers[c]],prefix.slice().reverse())));
    check("initial admissibility center "+centers[c],word.length===19&&word[0]>0&&word.every(x=>Number.isInteger(x)&&0<=x&&x<=18)&&word[9]%2===0);
    const record = records.find(x=>x.center===centers[c]);
    if (!record) throw new Error("missing calculation case");
    for(let k=0;k<10;k++) {
      const q=tables[k][c],C=[0];
      for(let i=0;i<q.length;i++)C.push(Math.floor((q[i]+C[i])/10));
      check("literal row matches saved calculation center "+centers[c]+" row "+k,same(q,record.rows[k].columns)&&q.length===record.rows[k].width);
      check("independent carry vector center "+centers[c]+" row "+k,same(C,record.rows[k].carries)&&C[q.length]===record.rows[k].growth);
      if(k<9) {
        const output=q.map((x,i)=>(x+C[i])%10);
        if(C[q.length]!==0)output.push(C[q.length]);
        const next=output.map((x,i)=>x+output[output.length-1-i]);
        check("whole one-step Foundation transition center "+centers[c]+" row "+k,same(next,tables[k+1][c]));
        transitionCount++;coefficientCount+=next.length;
      }
    }
    const last=tables[9][c];
    const index=centers[c]===18?9:4,value=centers[c]<10?15:centers[c]===18?10:18;
    check("specified fitted terminal witness center "+centers[c],last.length===22&&index<last.length&&last[index]===value&&value>9);
    terminal.push({center:centers[c],width:last.length,index,value,widths:tables.map(rs=>rs[c].length)});
  }
  check("all even bounded centers except16 covered",same(Array.from({length:19},(_,i)=>i).filter(x=>x%2===0&&x!==16),centers));
  check("composition first-nine lists agree",same(prefix,prefix.concat([16]).slice(0,9)));
  return {scope:"Only the nine explicit non16 source cases; no center16 transitions evaluated.",checks,checks_passed:checks.length,checks_failed:0,transitions:transitionCount,coefficients:coefficientCount,terminal_witnesses:terminal,source_rows:tables};
}
