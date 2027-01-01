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
