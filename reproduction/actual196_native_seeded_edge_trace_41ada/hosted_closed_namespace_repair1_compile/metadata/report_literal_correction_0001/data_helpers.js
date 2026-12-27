function(S,F,H) {
  const clone=x=>JSON.parse(JSON.stringify(x));
  const need=(ok,message)=>{if(!ok)throw Error(message);};
  const check=(id,ok,evidence)=>{need(!S.repair_checks.some(x=>x.id===id),"No comparison replay: "+id);const r={id,pass:!!ok,evidence};S.repair_checks.push(r);need(ok,id);return r;};
  const raw=path=>S.bodies[S.mapping[path]?.git_blob]??F.bodies[S.mapping[path]?.git_blob];
  const oldRaw=path=>F.bodies[F.mapping[path]?.git_blob];
  const archive=(path,pin)=>{
    const old=S.mapping[path];if(old&&old.git_blob!==pin.git_blob){
      const dst="history/reviewed_source_attempt_a754/"+path;
      if(F.mapping[path]?.git_blob===old.git_blob){
        need(!S.mapping[dst]||S.mapping[dst].git_blob===old.git_blob,"Exact predecessor history");
        S.mapping[dst]={...old,path:dst};
      }else{
        const draft="history/seeded_prepublication/"+old.git_blob+"/"+path;
        S.mapping[draft]={...old,path:draft};
      }
    }
  };
  const alias=(path,pin)=>{
    need(typeof pin.bytes==="number"&&/^[0-9a-f]{64}$/.test(pin.sha256)&&/^[0-9a-f]{40}$/.test(pin.git_blob),"Complete exact alias identity");
    archive(path,pin);const before=S.mapping[path],row={path,mode:"100644",bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob};
    S.mapping[path]=row;if(!before||before.git_blob!==row.git_blob)S.changes.push({path,before:before||null,after:row});return row;
  };
  const put=(path,value)=>{const pin=H.pin(value);const row=alias(path,pin);S.bodies[pin.git_blob]=value;return row;};
  const json=(path,value)=>put(path,JSON.stringify(value,null,2)+"\n");
  const rename=text=>S.naming_pairs.reduce((r,[a,b])=>r.split(a).join(b),text);
  const py=value=>{
    if(value===null)return "None";if(value===true)return "True";if(value===false)return "False";
    if(Array.isArray(value))return "["+value.map(py).join(", ")+"]";
    if(typeof value==="object")return "{"+Object.entries(value).map(([k,v])=>JSON.stringify(k)+": "+py(v)).join(", ")+"}";
    return JSON.stringify(value);
  };
  const derive=(path,pairs,{baseRaw,basePin,tag}={})=>{
    const before=baseRaw??oldRaw(path),beforePin=basePin??F.mapping[path];need(typeof before==="string","Exact retained source: "+path);
    let value=before;const operations=[];
    for(const pair of pairs){
      const [from,to,expected]=Array.isArray(pair)?pair:[pair.from,pair.to,pair.count];
      if(from===to)continue;
      const count=value.split(from).length-1;
      if(expected!==undefined)need(count===expected,"Exact literal occurrence count: "+path+" / "+from);
      if(!count)continue;
      const pre=H.pin(value),positions=[];let cursor=0,index;
      while((index=value.indexOf(from,cursor))!==-1){positions.push({before:index,after:index+positions.length*(to.length-from.length)});cursor=index+from.length;}
      value=value.split(from).join(to);
      operations.push({from,to,count,positions,before:pre,after:H.pin(value)});
    }
    const pin=put(path,value);let inverse=value;
    for(const op of [...operations].reverse()){
      for(const position of [...op.positions].reverse()){
        need(inverse.slice(position.after,position.after+op.to.length)===op.to,"Exact inverse span: "+path);
        inverse=inverse.slice(0,position.after)+op.from+inverse.slice(position.after+op.to.length);
      }
    }
    check("new_program_inverse_"+(tag??path),inverse===before,{before:beforePin,after:pin,operations:operations.length});
    const dp="derivations/report_literal_correction_0001/"+(tag??path).replaceAll("/","__")+".json";
    json(dp,{schema:"p196-exact-forward-inverse-source-text-derivation-v1",path,donor_commit:S.predecessor_operations_commit,
      before:beforePin,after:pin,operations,forward_exact:true,inverse_exact:true,subject_execution:0});
    S.derivations.push({path,old:beforePin,new:pin,operations:operations.length,derivation:dp});
    return pin;
  };
  const treePin=entries=>{
    let bytes=[];
    for(const row of [...entries].sort((a,b)=>a.sha256.localeCompare(b.sha256))){
      bytes=bytes.concat(Array.from(H.utf8("100644 "+row.sha256+"\0")));
      for(let i=0;i<40;i+=2)bytes.push(parseInt(row.git_blob.slice(i,i+2),16));
    }
    return H.sha1(H.concat(H.utf8("tree "+bytes.length+"\0"),new Uint8Array(bytes)));
  };
  return {clone,need,check,raw,oldRaw,alias,put,json,rename,py,derive,treePin};
}