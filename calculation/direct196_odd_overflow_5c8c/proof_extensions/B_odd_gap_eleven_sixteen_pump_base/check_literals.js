function checkSixteenPumpBase(s,references){
 const checks=[],record=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const reverse=n=>BigInt(String(n).split("").reverse().join("")),digits=n=>Array.from(String(n)).reverse().map(Number),pair=d=>d.map((x,i)=>x+d[d.length-1-i]);
 const normalize=q=>{const carry=[0],output=[];for(const x of q){output.push((x+carry.at(-1))%10);carry.push(Math.floor((x+carry.at(-1))/10));}return{carry,output};};
 const actualState=(q,n)=>{const z=normalize(q),g=z.carry[q.length],ext=z.output.concat(g?[g]:[]);return[g,z.carry[n],z.carry[q.length-n],g?(ext[q.length-n]??0):-1,n>0];};
 const terminal=(s,c)=>(s[4]||(c??0)>0)&&(c===null?s[1]===s[2]:c<=18&&c%2===0&&Math.floor((c+s[1])/10)===s[2]);
 const decode=(c,g)=>[g,Math.floor(c%4/2),c%2,Math.floor(c%64/4)-1,c>=64];
 const defs=new Map();for(const file of ["A124W3Data000.lean.txt","A124W3Data001.lean.txt","A124W3Tree.lean.txt"]){
  for(const m of references[file].matchAll(/def\s+(leaf\d{4}|fset)\s*:\s*CodeTree\s*:=\s*([^\n]+)/g))defs.set(m[1],m[2]);
 }
 const built=new Map();function tree(name){
  if(built.has(name))return built.get(name);const body=defs.get(name);if(body===undefined)throw Error("missing CodeTree "+name);
  const tokens=body.match(/\.node|\.empty|leaf\d{4}|\(|\)|\d+/g);let pos=0;
  function expr(){const token=tokens[pos++];if(token==="("){const t=expr();if(tokens[pos++]!==")")throw Error("CodeTree parenthesis");return t;}if(token===".empty")return null;if(token.startsWith("leaf"))return tree(token);if(token!==".node")throw Error("CodeTree token");return{key:Number(tokens[pos++]),rank:Number(tokens[pos++]),left:expr(),right:expr()};}
  const t=expr();if(pos!==tokens.length)throw Error("CodeTree extra tokens");built.set(name,t);return t;
 }
 const root=tree("fset"),lookup=w=>{const code=w.reduce((c,x)=>19*c+x,1),path=[];let t=root;while(t){path.push(t.key);if(code<t.key)t=t.left;else if(code>t.key)t=t.right;else return{code,rank:t.rank,path};}return{code,rank:null,path};};
 const values=s.numbers.map(BigInt),rows=s.numbers.slice(0,17).map(digits),q=rows.map(pair),widths=rows.map(r=>r.length),prefixes=[];
 record("18 exact natural values",values.length===18&&s.numbers.every(x=>/^[1-9][0-9]*$/.test(x)));
 record("seed is the original supplied seed and is not196",s.seed===s.numbers[0]&&values[0]!==196n);
 record("first palindrome exactly17",values.every((v,t)=>(v===reverse(v))===(t===17)));
 record("all17 supplied complete column rows",eq(q,s.rows));
 record("own width bound113",widths.every(w=>0<w&&w<=113));
 record("common cut m+2",s.commonCut===s.m+2);
 record("true oldest midpoint",s.trueOldestMidpoint===Math.floor(widths[0]/2));
 const maps=[];let sourceColumns=0,targetColumns=0,pathStates=0;
 for(let t=0;t<18;t++){
  if(t<17)record("decimal addition "+t,values[t]+reverse(values[t])===values[t+1]);
  if(t<17){const d=rows[t];record("canonical digits "+t,d.every(x=>0<=x&&x<=9)&&d.at(-1)>0&&d.reduce((v,x,i)=>v+BigInt(x)*10n**BigInt(i),0n)===values[t]);const found=lookup(q[t].slice(0,3));prefixes.push({time:t,word:q[t].slice(0,3),...found});record("original FwdW3 lookup "+t,found.rank===0,found);}
  if(t<16){
   const word=q[t],target=q[t+1],z=normalize(word),g=z.carry[word.length],ext=z.output.concat(g?[g]:[]),N=word.length+g;
   record("original carry and width "+t,g===s.growth[15-t]&&N===target.length);
   record("entire target-width map "+t,Array.from({length:N},(_,i)=>(ext[i]??0)+(ext[N-1-i]??0)).every((x,i)=>x===target[i]));
   let local=true;
   for(let i=0;i<word.length;i++){
    const a=actualState(word,i),b=actualState(word,i+1),x=word[i],next=[g,Math.floor((x+a[1])/10),b[2],g?(x+b[2])%10:-1,true],emitted=(x+a[1])%10+(g?Math.max(0,a[3]):(x+b[2])%10);
    if(!(x<=18&&(a[4]||x>0)&&b[2]<=1&&Math.floor((x+b[2])/10)===a[2]&&eq(next,b)&&emitted===target[i]))local=false;
   }
   record("all original Transition and emit columns "+t,local);
   for(let i=0;i<=s.commonCut;i++){record("original actualState row"+(16-t)+" cut"+i,eq(actualState(word,i),decode(s.states[i][15-t],s.growth[15-t])));pathStates++;}
   sourceColumns+=word.length;targetColumns+=N;
   maps.push({ordinaryTime:t,inverseRow:16-t,width:word.length,targetWidth:N,growth:g,commonCutState:actualState(word,s.commonCut),trueMidpointState:actualState(word,s.trueOldestMidpoint)});
  }
 }
 const current=q[16],oldest=q[0],middle=oldest.length%2?oldest[Math.floor(oldest.length/2)]:null;
 record("complete current gap11 word",eq(current,[11,11,...Array(s.m).fill(0),11,11,11,0,11,11,11,...Array(s.m).fill(0),11,11])&&current.length===2*s.m+11);
 record("current binary and carry1",current.every(x=>x===0||x===11)&&normalize(current).carry[current.length]===1);
 record("oldest literal common-cut slice",eq(oldest.slice(s.commonCut,oldest.length-s.commonCut),s.oldestCentre));
 record("original Terminal at true oldest midpoint",terminal(actualState(oldest,s.trueOldestMidpoint),middle));
 return{status:"EXACT_LITERAL_COMPUTATION_ONLY_LEAN_PENDING",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,counts:{canonicalRows:17,decimalSteps:17,fullOwnWidthMaps:16,sourceColumns,targetColumns,retainedActualStates:pathStates,forwardPrefixes:17},prefixes,maps,literals:{oldestInputCentre:middle,oldestCommonSlice:s.oldestCentre,commonCutStates:maps.slice().reverse().map(x=>x.commonCutState),midpointStates:maps.slice().reverse().map(x=>x.trueMidpointState)},p196:"UNDECIDED; the ordinary seed is not196 and no actual196 entry or numeric clock hypothesis is supplied."};
}

