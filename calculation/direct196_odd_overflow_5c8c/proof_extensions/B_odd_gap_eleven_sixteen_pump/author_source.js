function authorSixteenPump(templateSource,templateAudit,data) {
  function need(ok,label){if(!ok)throw new Error(label);}
  const oldName="BOddGapElevenFifteenPump",newName="BOddGapElevenSixteenPump";
  const dataNames=["prefixData","cycleData","suffixData"];
  const initialTriples=[[11,11,0],[5,15,9],[2,17,14],[1,8,17],[10,7,9],[9,17,1],[4,18,10],[2,9,5],[1,4,12],[10,3,9]];
  need(data.growth.length===16&&data.growth.every(x=>x===0||x===1),"sixteen actual growth bits");
  for(const key of ["pumpCodes","endCodes"])need(data[key].length===16,"sixteen "+key);
  need(data.prefix.length===41&&data.cycle.length===32&&data.suffix.length===12,"selected41/32/12 path lengths");
  for(const [key,word] of [["prefix",[11,11,...Array(39).fill(0)]],["cycle",Array(32).fill(0)],["suffix",Array(12).fill(0)]]){
    need(data[key].every((e,i)=>e.inputs.length===16&&e.nextCodes.length===16&&e.output===word[i]),"whole supplied "+key);
  }
  const triples=[[11,11,0],...Array.from({length:16},(_,r)=>data.prefix.slice(0,3).map(e=>e.inputs[r]))];
  need(JSON.stringify(triples.slice(0,10))===JSON.stringify(initialTriples),"exact reused first ten guard triples");
  const extra=JSON.stringify(triples.slice(10));
  const oldExtra="[[5,1,14],[2,10,16],[1,5,8],[10,4,4],[9,14,9],[4,17,4]]";
  function declReplace(s,name,next,body){
    const start=s.indexOf("def "+name),end=s.indexOf(next,start);
    need(start>=0&&end>start,"declaration boundary "+name);
    return s.slice(0,start)+body+"\n\n"+s.slice(end);
  }
  const render=es=>"[\n"+es.map(e=>"  ("+JSON.stringify(e.inputs)+","+JSON.stringify(e.nextCodes)+")").join(",\n")+"\n]";
  let source=templateSource.replaceAll(oldName,newName);
  const docStart=source.indexOf("/-!"),docEnd=source.indexOf("-/",docStart)+2;
  source=source.slice(0,docStart)+`/-!\nSOURCE_ONLY_UNCOMPILED.\nA supplied sixteen-row finite-centre family with m = 51 + 32*k.\nThe complete 41-column prefix, 32-column closed cycle and 12-column exit\nare copied from the selected expanded data packet. Original Transition,\nproductStep, Run, checkedRun and centreRows semantics are retained.\nNo ordinary-history realization for every k, actual196 membership, or\ncoverage of arbitrary sixteen-row histories is asserted.\n-/`+source.slice(docEnd);
  source=declReplace(source,"growth","def initialStates",`def growth : List Nat := ${JSON.stringify(data.growth)}`);
  source=declReplace(source,"initialStates","def decode (",`def initialStates : List State := [${data.growth.map(h=>"initial "+h).join(",")}]`);
  source=source.replace("(List.range 15).map","(List.range 16).map");
  source=declReplace(source,"pumpState","def endState",`def pumpState : List State := decode ${JSON.stringify(data.pumpCodes)}`);
  source=declReplace(source,"endState","def prefixData",`def endState : List State := decode ${JSON.stringify(data.endCodes)}`);
  for(let i=0;i<dataNames.length;i++){
    const next=i<2?"def "+dataNames[i+1]:"def prefixWord";
    source=declReplace(source,dataNames[i],next,`def ${dataNames[i]} : List (List Nat × List Nat) :=\n${render(data[["prefix","cycle","suffix"][i]])}`);
  }
  source=source.replace("(List.range 15).map","(List.range 16).map");
  source=source.replaceAll(oldExtra,extra);
  source=source.replaceAll("centreRows endState.reverse [14,14]=some [11,11,11,0,11,11,11]",
    "centreRows endState.reverse "+JSON.stringify(data.centreInput)+"=some "+JSON.stringify(data.centreOutput));
  let audit=templateAudit.replaceAll(oldName,newName).replaceAll(oldExtra,extra);
  audit=audit.replaceAll("centreRows endState.reverse [14,14]=some [11,11,11,0,11,11,11]",
    "centreRows endState.reverse "+JSON.stringify(data.centreInput)+"=some "+JSON.stringify(data.centreOutput));
  need(!source.includes("(List.range 15)")&&!source.includes(oldName),"no old row decoder or module");
  return {source,audit,triples,extraTriples:triples.slice(10)};
}

function buildSixteenPumpSource(templateSource,templateAudit,data){
const normalized={growth:data.growth,pumpCodes:data.cycle[0].before,endCodes:data.suffix.at(-1).after,centreInput:data.centreChain[0],centreOutput:data.centreChain.at(-1)};
for(const name of ["prefix","cycle","suffix"])normalized[name]=data[name].map((e,i)=>({inputs:e.inputs,nextCodes:e.after,output:name==="prefix"&&i<2?11:0}));
return authorSixteenPump(templateSource,templateAudit,normalized);}
