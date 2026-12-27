/* Bounded exact integer, original-column, Terminal and existing CodeTree checks. No graph enumeration or Lean execution. */
function checkFourteenOrdinary(samples, references) {
  const checks=[],details=[];
  const record=(name,ok,detail)=>checks.push({name,ok:!!ok,...(detail===undefined?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const digits=n=>Array.from(String(n)).reverse().map(Number);
  const reverse=n=>BigInt(Array.from(String(n)).reverse().join(""));
  const pair=d=>d.map((x,i)=>x+d[d.length-1-i]);
  const norm=q=>{const carry=[0],output=[];for(const x of q){output.push((x+carry[carry.length-1])%10);carry.push(Math.floor((x+carry[carry.length-1])/10));}return {carry,output};};
  const state=(q,n)=>{const z=norm(q),g=z.carry[q.length],ext=z.output.concat(g?[g]:[]);return [g,z.carry[n],z.carry[q.length-n],g?(ext[q.length-n]??0):-1,n>0];};
  const decode=(c,g)=>[g,Math.floor(c%4/2),c%2,Math.floor(c%64/4)-1,c>=64];
  const advance=(q,i)=>{const z=norm(q),g=z.carry[q.length],e=z.output.concat(g?[g]:[]);return (e[i]??0)+(e[e.length-1-i]??0);};
  const terminal=(s,c)=> (s[4]||((c??0)>0))&&(c===null?s[1]===s[2]:c<=18&&c%2===0&&Math.floor((c+s[1])/10)===s[2]);
  const defs=new Map();
  for(const file of ["A124W3Data000.lean.txt","A124W3Data001.lean.txt","A124W3Tree.lean.txt"]){
    const re=/def\s+(leaf\d{4}|fset)\s*:\s*CodeTree\s*:=\s*([^\n]+)/g;
    for(const m of references[file].matchAll(re))defs.set(m[1],m[2]);
  }
  const built=new Map();
  function tree(name){
    if(built.has(name))return built.get(name);
    const tokens=defs.get(name).match(/\.node|\.empty|leaf\d{4}|\(|\)|\d+/g);let p=0;
    function expr(){const x=tokens[p++];if(x==="("){const z=expr();if(tokens[p++]!==")")throw Error("CodeTree closing parenthesis");return z;}if(x===".empty")return null;if(x.startsWith("leaf"))return tree(x);if(x!==".node")throw Error("CodeTree token "+x);const key=Number(tokens[p++]),rank=Number(tokens[p++]),left=expr(),right=expr();return{key,rank,left,right};}
    const result=expr();if(p!==tokens.length)throw Error("CodeTree trailing tokens");built.set(name,result);return result;
  }
  const fset=tree("fset");
  const lookup=(w)=>{let code=w.reduce((c,x)=>c*19+x,1),t=fset,path=[];while(t){path.push(t.key);if(code<t.key)t=t.left;else if(t.key<code)t=t.right;else return{code,rank:t.rank,path};}return{code,rank:null,path};};
  record("three exact samples",samples.length===3);
  record("tail order and parameter",[...samples].every((s,j)=>eq([s.p,s.q,s.h,s.m],[[0,1,0,21],[0,1,1,29],[1,0,0,17]][j])));
  let canonicalCount=0,stepCount=0,sourceMapColumns=0,targetMapColumns=0,cutCount=0,prefixCount=0;
  for(let j=0;j<samples.length;j++){
    const s=samples[j],values=s.numbers.map(BigInt),oldDigits=s.numbers.slice(0,15).map(digits),oldWords=oldDigits.map(pair),widths=oldDigits.map(x=>x.length);
    record(`sample${j}: sixteen exact natural values`,values.length===16&&s.numbers.every(x=>/^[1-9][0-9]*$/.test(x)));
    record(`sample${j}: original seed`,s.seed===s.numbers[0]&&values[0]!==196n);
    record(`sample${j}: first palindrome exactly15`,values.every((v,t)=>(v===reverse(v))===(t===15)));
    record(`sample${j}: width bound69`,widths.every(w=>0<w&&w<=69));
    record(`sample${j}: complete supplied pair words`,eq(oldWords,s.rows));
    record(`sample${j}: cut is m+3`,s.cut===s.m+3);
    const sampleDetail={sample:j,p:s.p,q:s.q,h:s.h,m:s.m,seed:s.seed,oldestWidth:widths[0],currentWidth:widths[14],cut:s.cut,canonicalRows:[],physicalMaps:[],prefixes:[]};
    for(let t=0;t<16;t++){
      if(t<15){record(`sample${j}: decimal step${t}`,values[t]+reverse(values[t])===values[t+1]);stepCount++;}
      if(t<15){
        const ds=oldDigits[t],value=ds.reduce((z,d,i)=>z+BigInt(d)*10n**BigInt(i),0n);
        record(`sample${j}: canonical row${t}`,ds.every(x=>x>=0&&x<=9)&&ds[ds.length-1]>0&&value===values[t]);
        canonicalCount++;sampleDetail.canonicalRows.push({time:t,width:ds.length,value:s.numbers[t]});
        const l=lookup(oldWords[t].slice(0,3));record(`sample${j}: FwdW3 prefix${t}`,l.rank===0,{word:oldWords[t].slice(0,3),...l});prefixCount++;sampleDetail.prefixes.push({time:t,word:oldWords[t].slice(0,3),...l});
      }
      if(t<14){
        const q=oldWords[t],target=oldWords[t+1],z=norm(q),g=z.carry[q.length],n=s.cut,actual=state(q,n),expected=decode(s.states[n][13-t],s.growth[13-t]),N=q.length+g;
        record(`sample${j}: same growth and nextWidth${t}`,g===s.growth[13-t]&&N===target.length);
        record(`sample${j}: full target-width map${t}`,Array.from({length:N},(_,i)=>advance(q,i)).every((x,i)=>x===target[i]));
        let local=true;for(let i=0;i<q.length;i++){
          const a=state(q,i),b=state(q,i+1),input=q[i],next=[g,Math.floor((input+a[1])/10),b[2],g?(input+b[2])%10:-1,true];
          const emitted=(input+a[1])%10+(g?Math.max(0,a[3]):(input+b[2])%10);
          if(!(input<=18&&(a[4]||input>0)&&b[2]<=1&&Math.floor((input+b[2])/10)===a[2]&&eq(next,b)&&emitted===target[i]))local=false;
        }
        record(`sample${j}: all original full-column transition and emit${t}`,local);
        record(`sample${j}: same actual midpoint State${t}`,eq(actual,expected));
        sourceMapColumns+=q.length;targetMapColumns+=N;cutCount++;
        sampleDetail.physicalMaps.push({time:t,width:q.length,nextWidth:N,growth:g,sourceColumns:q.length,targetColumns:N,cut:n,actualState:actual});
      }
    }
    const word=[11,11,...Array(s.m).fill(0),11,11,11,0,11,11,11,...Array(s.m).fill(0),11,11],current=oldWords[14],oldest=oldWords[0],oldestState=state(oldest,s.cut),centre=oldest.length%2?oldest[Math.floor(oldest.length/2)]:null;
    record(`sample${j}: complete current gap11 word`,eq(current,word)&&current.length===2*s.m+11);
    record(`sample${j}: global current binary and carry1`,current.every(x=>x===0||x===11)&&norm(current).carry[current.length]===1);
    record(`sample${j}: oldest width and true midpoint`,oldest.length===2*s.cut+1-s.growth[13]&&Math.floor(oldest.length/2)===s.cut);
    record(`sample${j}: exact five current middle columns`,eq(current.slice(s.cut,s.cut+5),[11,11,0,11,11]));
    record(`sample${j}: correct odd/even input centre`,centre===[0,null,14][j]);
    record(`sample${j}: original Terminal at true oldest midpoint`,terminal(oldestState,centre),{oldestState,centre});
    sampleDetail.oldestCentre=centre;details.push(sampleDetail);
  }
  return {status:"BOUNDED_LITERAL_JS_CHECKS_ONLY_LEAN_UNEXECUTED",counts:{canonicalRows:canonicalCount,decimalSteps:stepCount,sourceMapColumns,targetMapColumns,cutStates:cutCount,FwdW3Prefixes:prefixCount},passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).length,checks,details};
}
