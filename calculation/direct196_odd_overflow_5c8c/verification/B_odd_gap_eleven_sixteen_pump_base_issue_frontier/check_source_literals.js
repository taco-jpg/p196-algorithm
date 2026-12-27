function reviewOrdinarySixteen(source,audit,sample,references,definitionMetadata,typeMetadata){
  const checks=[],check=(name,passed,detail)=>checks.push({name,passed:!!passed,...(detail===undefined?{}:{detail})});
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b),compact=s=>s.replace(/\b_hr\b/g,"hr").replace(/\s+/g,"");
  function definition(name){const begin=source.indexOf("def "+name+" ");if(begin<0)throw Error("Missing definition "+name);let end=source.length;for(const m of source.slice(begin+4).matchAll(/^(?:def |theorem |private theorem |#print |end )/gm)){end=begin+4+m.index;break;}return source.slice(begin,end).trim();}
  function firstList(name){const s=definition(name),start=s.indexOf("[");let depth=0;for(let i=start;i<s.length;i++){if(s[i]==="[")depth++;if(s[i]==="]"&&--depth===0)return s.slice(start,i+1);}throw Error("list "+name);}
  const natList=name=>JSON.parse(firstList(name)),valueText=firstList("forwardValues").slice(1,-1).split(",").map(x=>x.trim()),numbers=valueText.map(BigInt);
  const digits=natList("digitRows"),widths=natList("sourceWidth"),growth=natList("growth"),prefixes=natList("expectedPrefixes");
  const stateList=name=>[...firstList(name).matchAll(/⟨([^]*?)⟩/g)].map(m=>m[1].split(",").map(x=>x.trim()==="true"?true:x.trim()==="false"?false:Number(x.trim())));
  const commonStates=stateList("expectedCommonCutStates"),midpointStates=stateList("expectedMidpointStates");
  const reverseNat=n=>{let result=0n;for(let q=n;q>0n;q=q/10n)result=10n*result+q%10n;return result;};
  const digitValue=d=>{let acc=0n;for(let i=d.length-1;i>=0;i--)acc=acc*10n+BigInt(d[i]);return acc;};
  const qrows=digits.map(d=>d.map((x,i)=>x+d[d.length-1-i]));
  const normalize=q=>{const carries=[0],out=[];for(let i=0;i<q.length;i++){const sum=q[i]+carries[i];out.push(sum%10);carries.push(Math.floor(sum/10));}return{carries,out,overflow:carries[q.length]};};
  const normalized=qrows.map(normalize);
  const originalState=(r,i)=>{const q=qrows[r],z=normalized[r],L=widths[r],at=L-i,delay=z.overflow===0?-1:(at<L?z.out[at]:z.carries[L]);return[z.carries[L],z.carries[i],z.carries[at],delay,i>0];};
  const code=s=>(s[4]?64:0)+4*(s[3]+1)+2*s[1]+s[2];
  const originalTransition=(s,x,t)=>x<=18&&(s[4]||x>0)&&t[2]<=1&&Math.floor((x+t[2])/10)===s[2]&&equal(t,[s[0],Math.floor((x+s[1])/10),t[2],s[0]===0?-1:(x+t[2])%10,true]);
  const originalEmit=(s,x,b)=>s[0]===0?(x+s[1])%10+(x+b)%10:(x+s[1])%10+Math.max(0,s[3]);
  check("only the two accepted direct imports",equal(source.split("\n").filter(x=>x.startsWith("import ")),["import P196.Direct196Overflow.AZeroFullColumns","import P196.Agent124ForwardInvariant.A124W3Tree"]));
  check("source scope is singleton Fin1",/def parameter \(_sample : Fin 1\) : Nat := 51/.test(source));
  check("no sorry custom axiom unsafe or external native proof",!/^\s*(?:axiom|opaque|unsafe)\b|\bsorry\b|\badmit\b|\bnative_decide\b/m.test(source.replace(/\/-[^]*?-\//g,"")));
  check("explicit source options",equal([...source.matchAll(/^set_option (\S+) (\S+)$/gm)].map(m=>[m[1],m[2]]),[["autoImplicit","false"],["Elab.async","false"],["maxRecDepth","100000"],["maxHeartbeats","10000000"]]));
  check("no pending pump import",!/^import .*Pump$/m.test(source));
  check("exact 18 natural literals",numbers.length===18&&valueText.every(x=>/^[1-9][0-9]*$/.test(x)));
  check("exact saved orbit literal list",equal(valueText,sample.numbers));
  check("seed definition uses first actual value",definition("seed").includes("(forwardValues sample).getD 0 0"));
  check("seed is not196",numbers[0]!==196n&&sample.seed===valueText[0]);
  check("source list dimensions",digits.length===17&&widths.length===17&&growth.length===16&&prefixes.length===17&&commonStates.length===16&&midpointStates.length===16);
  check("same growth vector",equal(growth,sample.growth));
  for(let i=0;i<18;i++)check("first-palindrome status at time "+i,(numbers[i]===reverseNat(numbers[i]))===(i===17));
  for(let i=0;i<17;i++)check("exact original step at time "+i,numbers[i]+reverseNat(numbers[i])===numbers[i+1]);
  const rowFacts=[],mapFacts=[],stateFacts=[];
  let columnMaps=0,transitionPoints=0,retainedStatePoints=0;
  for(let r=0;r<17;r++){
    const d=digits[r],q=qrows[r],L=widths[r],time=16-r;
    check("canonical digits row "+r,L===d.length&&0<L&&L<=113&&d.every(x=>Number.isInteger(x)&&0<=x&&x<=9)&&d[L-1]>0);
    check("same numeric representative row "+r,digitValue(d)===numbers[time]);
    check("saved complete columns row "+r,equal(q,sample.rows[time]));
    check("own width row "+r,L===sample.widths[time]);
    check("expected prefix row "+r,equal(q.slice(0,3),prefixes[r]));
    rowFacts.push({row:r,ordinaryTime:time,width:L,prefix:q.slice(0,3),value:valueText[time]});
    if(r>0){
      const z=normalized[r],N=L+z.overflow,ext=z.out.concat(z.overflow?[z.overflow]:[]),target=ext.map((x,i)=>x+ext[N-1-i]);
      check("carry and exact own target width row "+r,z.overflow===growth[r-1]&&N===widths[r-1]);
      check("all complete target columns row "+r,equal(target,qrows[r-1]));columnMaps+=N;
      let good=true;
      for(let i=0;i<L;i++){const a=originalState(r,i),b=originalState(r,i+1);if(!originalTransition(a,q[i],b)||originalEmit(a,q[i],b[2])!==qrows[r-1][i])good=false;transitionPoints++;}
      check("original full-column Transition and emit row "+r,good,{columns:L});
      let stateGood=true;
      for(let i=0;i<=sample.commonCut;i++){if(code(originalState(r,i))!==sample.states[i][r-1])stateGood=false;retainedStatePoints++;}
      check("all retained actualState codes row "+r,stateGood,{cuts:[0,sample.commonCut]});
      const atCommon=originalState(r,53),atMid=originalState(r,54);
      check("source common-cut state row "+r,equal(atCommon,commonStates[r-1]));
      check("source true-oldest-midpoint state row "+r,equal(atMid,midpointStates[r-1]));
      const half=sample.inputs.map(v=>v[r-1]),centre=sample.centreChain[16-r];
      check("same whole word from supplied input and centre row "+r,equal(q,half.concat(centre,half.slice().reverse())));
      mapFacts.push({row:r,sourceWidth:L,targetWidth:N,growth:z.overflow,sourceColumns:L,targetColumns:N});
      stateFacts.push({row:r,commonCut:atCommon,trueOldestMidpoint:atMid});
    }
  }
  check("sample common-cut and midpoint aliases",sample.m===51&&sample.k===0&&sample.commonCut===53&&sample.cut===53&&sample.trueOldestMidpoint===54&&sample.oldestTrueMidpoint===54);
  check("source midpoint is oldest own-width half",compact(definition("midpoint")).includes("sourceWidthsample16/2"));
  check("source state slices retain all original 16 rows",compact(definition("sourceStates")).includes("(List.range16).mapfunr=>actualState(sourceWidthsample(r+1))(columnssample(r+1))n"));
  const expectedWord=[11,11,...Array(51).fill(0),11,11,11,0,11,11,11,...Array(51).fill(0),11,11];
  check("complete current forced word",equal(qrows[0],expectedWord)&&widths[0]===113);
  check("binary current row and carry1",qrows[0].every(x=>x===0||x===11)&&normalized[0].overflow===1);
  check("same oldest width108",widths[16]===108);
  check("common53 leaves exact centre77",equal(qrows[16].slice(53,55),[7,7])&&equal(natList("expectedOldestSlice"),[7,7])&&equal(sample.oldestCentre,[7,7]));
  check("inputCenter none at true midpoint54",widths[16]%2===0&&/def oldestCentre[^]*:= none/.test(definition("oldestCentre")));
  const terminalState=originalState(16,54);
  check("original Terminal at true midpoint",terminalState[4]===true&&terminalState[1]===terminalState[2]);
  const centreFacts=[];
  for(let r=16;r>0;r--){
    const current=qrows[r].slice(53,widths[r]-53),s=originalState(r,53);let carry=s[1],ds=[];
    for(const x of current){ds.push((x+carry)%10);carry=Math.floor((x+carry)/10);}
    if(s[0]===1)ds.push(Math.max(0,s[3]));
    const next=ds.map((x,i)=>x+ds[ds.length-1-i]),expected=qrows[r-1].slice(53,widths[r-1]-53);
    check("same finite centre normalization row "+r,carry===s[2]&&equal(next,expected));
    centreFacts.push({row:r,input:current,low:s[1],high:s[2],delay:s[3],output:next});
  }
  check("finite centre final seven",equal(qrows[0].slice(53,60),[11,11,11,0,11,11,11]));
  const definitions=new Map(),treeCache=new Map();
  for(const name of ["A124W3Data000.lean.txt","A124W3Data001.lean.txt","A124W3Tree.lean.txt"])
    for(const m of references[name].matchAll(/^def (leaf\d{4}|fset) : CodeTree := ([^\n]+)$/gm))definitions.set(m[1],m[2]);
  function tree(name){
    if(treeCache.has(name))return treeCache.get(name);
    const body=definitions.get(name);if(body===undefined)throw Error("missing tree "+name);
    const tokens=body.match(/\.node|\.empty|leaf\d{4}|[()]|\d+/g);let at=0;
    function node(){
      const token=tokens[at++];
      if(token==="("){const child=node();if(tokens[at++]!==")")throw Error("tree paren");return child;}
      if(token===".empty")return null;
      if(/^leaf/.test(token))return tree(token);
      if(token!==".node")throw Error("tree syntax");
      return [Number(tokens[at++]),Number(tokens[at++]),node(),node()];
    }
    const result=node();if(at!==tokens.length)throw Error("tree trailing");treeCache.set(name,result);return result;
  }
  check("original wordCode definition",references["PrefixCertificate.lean"].includes("def wordCode (w : Word) : Nat := w.foldl (fun a d => 19 * a + d) 1"));
  check("original lookupC semantics",references["Agent124CodeCert.lean.txt"].includes("cond (Nat.blt c k) (lookupC l c) (cond (Nat.blt k c) (lookupC rt c) (some r))"));
  const root=tree("fset"),lookups=[];
  for(let r=0;r<17;r++){const w=qrows[r].slice(0,3),key=w.reduce((n,x)=>n*19+x,1),path=[];let t=root,rank=null;
    while(t){path.push({key:t[0],rank:t[1]});if(key===t[0]){rank=t[1];break;}t=t[key<t[0]?2:3];}
    check("actual FwdW3 rank0 row "+r,rank===0,{word:w,key,rank});lookups.push({row:r,word:w,key,rank,path});
  }
  const ns="Direct196Overflow.BOddGapElevenSixteenPumpBase";
  for(const d of definitionMetadata)check("complete definition metadata "+d.name,source.includes(d.body)&&definition(d.name).startsWith(d.body.replace(/^\/--[^]*?-\/\s*/,"").trim()));
  const publicNames=typeMetadata.map(t=>t.name),declared=[...source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]);
  check("exact five public endpoints",equal(declared,publicNames)&&publicNames.length===5);
  for(const t of typeMetadata){
    const from=source.indexOf("theorem "+t.name),end=source.indexOf(" := by",from),header=source.slice(from,end),split=header.indexOf(" :\n");
    const binders=header.slice(("theorem "+t.name).length,split).trim(),proposition=header.slice(split+2).trim();
    const full=binders?"∀ "+binders+",\n"+proposition:proposition;
    check("complete source type "+t.name,compact(full)===compact(t.type));
    const binding="@"+ns+"."+t.name,endAudit=audit.indexOf(binding),startAudit=audit.lastIndexOf("example :",endAudit),raw=audit.slice(startAudit+"example :".length,endAudit).trim().replace(/:=\s*$/,"").trim();
    check("complete full5 type "+t.name,compact(raw)===compact(t.type));
    check("fully qualified source axiom request "+t.name,source.includes("#print axioms "+ns+"."+t.name));
    check("fully qualified audit axiom request "+t.name,audit.includes("#print axioms "+ns+"."+t.name));
  }
  check("audit exact sole import",equal(audit.split("\n").filter(x=>x.startsWith("import ")),["import P196."+ns]));
  check("audit owner openings preserved",audit.includes("open DecimalDigits FoldedDecimal Agent107.FoldedTransducer")&&audit.includes("open Agent124.CodeCert SevenColumn.Certificate"));
  return{status:"INDEPENDENT_SOURCE_AND_LITERAL_REVIEW_ONLY",passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks,
    counts:{naturalValues:18,decimalSteps:17,canonicalRows:17,fullOwnWidthMaps:16,targetColumnCoordinates:columnMaps,originalTransitionEmissionPoints:transitionPoints,retainedActualStatePoints:retainedStatePoints,independentForwardLookups:17,finiteCentreSteps:16,publicTypes:5},
    rowFacts,mapFacts,stateFacts,centreFacts,lookups,scope:"Supplied literal ordinary witness only. No graph/frontier search, native Lean or accepted-proof replay. No actual196 ancestor, arbitrary cycle count realization, or finite-language coverage claim."};
}
