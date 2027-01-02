function packFibreContinuation(result){
 const p=result.continuation&&result.continuation.partialFibre;
 if(!p)return {schema:"LOSSLESS_MEMO_COMPONENT_DICTIONARY_V2",result};
 const bank=[],index=new Map();
 function enc(s){if(index.has(s))return index.get(s);const i=bank.length;index.set(s,i);bank.push(s);return i;}
 const memo=p.memo.map(([key,words])=>{const slash=key.indexOf("/"),bar=key.indexOf("|"),q=key.slice(bar+1);return [[Number(key.slice(0,slash)),enc(key.slice(slash+1,bar)),...(q?q.split(";").map(enc):[])],words];});
 const partialFibre={word:p.word,memo_encoding:p.memo_encoding,component_bank:bank,encoded_memo:memo};
 return {schema:"LOSSLESS_MEMO_COMPONENT_DICTIONARY_V2",result:{...result,continuation:{...result.continuation,partialFibre}}};
}
function unpackFibreContinuation(archive){
 if(archive.schema!=="LOSSLESS_MEMO_COMPONENT_DICTIONARY_V2")throw Error("Memo dictionary schema");
 const r=archive.result,p=r.continuation&&r.continuation.partialFibre;if(!p||!p.encoded_memo)return r;
 const partialFibre={word:p.word,memo_encoding:p.memo_encoding,memo:p.encoded_memo.map(([v,words])=>[v[0]+"/"+p.component_bank[v[1]]+"|"+v.slice(2).map(i=>p.component_bank[i]).join(";"),words])};
 return {...r,continuation:{...r.continuation,partialFibre}};
}


function packResearchArchive(result,base,baseRoute) {
  const r=packFibreContinuation(result), f=r.result.full_observer, b=base.full_observer;
  const counts=b.banks.map(x=>x.length);
  for(let d=0;d<b.banks.length;d++)for(let i=0;i<counts[d];i++)
    if(JSON.stringify(f.banks[d][i])!==JSON.stringify(b.banks[d][i]))throw Error("Changed baseline bank");
  const delta={schema:"EXACT_OBSERVER_BANK_PREFIX_DELTA_V1",base_route:baseRoute,base_counts:counts,
    append:f.banks.map((x,d)=>x.slice(counts[d])),observed_words:f.observed_words,
    projection_checks:f.projection_checks,state_counts:f.state_counts};
  const data={...r,result:{...r.result,full_observer:delta}};
  function enc(v){
    if(typeof v==="string"&&v.length>=128){
      const parts=[];let cursor=0;const re=/(.)\1{11,}/g;let m;
      while((m=re.exec(v))!==null){if(m.index>cursor)parts.push(v.slice(cursor,m.index));parts.push([m[1],m[0].length]);cursor=m.index+m[0].length;}
      if(cursor<v.length)parts.push(v.slice(cursor));
      const out={"$p196_rle_v1":parts};return JSON.stringify(out).length<JSON.stringify(v).length?out:v;
    }
    if(Array.isArray(v))return v.map(enc);
    if(v&&typeof v==="object"){if(Object.prototype.hasOwnProperty.call(v,"$p196_rle_v1"))throw Error("Reserved RLE key");return Object.fromEntries(Object.entries(v).map(([k,x])=>[k,enc(x)]));}
    return v;
  }
  return {schema:"EXACT_FIBRE_BASE_DELTA_AND_STRING_RLE_V1",archive:enc(data)};
}
function unpackResearchArchive(packed,base,baseRoute) {
  if(packed.schema!=="EXACT_FIBRE_BASE_DELTA_AND_STRING_RLE_V1")throw Error("Archive schema");
  function dec(v){
    if(Array.isArray(v))return v.map(dec);
    if(v&&typeof v==="object"){
      if(Object.prototype.hasOwnProperty.call(v,"$p196_rle_v1")){
        if(Object.keys(v).length!==1||!Array.isArray(v.$p196_rle_v1))throw Error("Malformed RLE");
        return v.$p196_rle_v1.map(x=>{if(typeof x==="string")return x;
          if(!Array.isArray(x)||x.length!==2||typeof x[0]!=="string"||x[0].length!==1||!Number.isSafeInteger(x[1])||x[1]<12||x[1]>10000000)throw Error("Malformed run");
          return x[0].repeat(x[1]);}).join("");
      }
      return Object.fromEntries(Object.entries(v).map(([k,x])=>[k,dec(x)]));
    }return v;
  }
  const a=dec(packed.archive),d=a.result.full_observer,b=base.full_observer;
  if(d.schema!=="EXACT_OBSERVER_BANK_PREFIX_DELTA_V1"||JSON.stringify(d.base_route)!==JSON.stringify(baseRoute)||d.base_counts.some((n,i)=>n!==b.banks[i].length))throw Error("Baseline identity");
  const full={banks:d.append.map((x,i)=>b.banks[i].concat(x)),observed_words:d.observed_words,projection_checks:d.projection_checks,state_counts:d.state_counts};
  return unpackFibreContinuation({...a,result:{...a.result,full_observer:full}});
}
