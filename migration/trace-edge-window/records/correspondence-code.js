return function correspondence(H){
 function lines(s){const out=[];let p=0;while(p<s.length){let e=s.indexOf("\n",p);if(e<0)e=s.length;else e++;out.push({text:s.slice(p,e),start:p,end:e});p=e;}return out;}
 function spans(a,b){
  if(a===b)return [];
  const A=lines(a),B=lines(b),am=new Map(),bm=new Map();
  A.forEach((x,i)=>{const v=am.get(x.text)||[];v.push(i);am.set(x.text,v);});
  B.forEach((x,i)=>{const v=bm.get(x.text)||[];v.push(i);bm.set(x.text,v);});
  const candidates=[];for(let i=0;i<A.length;i++){const x=A[i].text;if(am.get(x).length===1&&bm.get(x)?.length===1)candidates.push({a:i,b:bm.get(x)[0]});}
  const tails=[],prev=new Array(candidates.length).fill(-1);
  for(let i=0;i<candidates.length;i++){let lo=0,hi=tails.length;while(lo<hi){const m=(lo+hi)>>1;if(candidates[tails[m]].b<candidates[i].b)lo=m+1;else hi=m;}if(lo)prev[i]=tails[lo-1];tails[lo]=i;}
  const anchors=[];let q=tails.at(-1);while(q!==undefined&&q>=0){anchors.push(candidates[q]);q=prev[q];}anchors.reverse();
  const out=[];let ap=0,bp=0;
  function gap(ae,be){let x=a.slice(ap,ae),y=b.slice(bp,be),front=0;while(front<Math.min(x.length,y.length)&&x[front]===y[front])front++;let tail=0;while(tail<Math.min(x.length,y.length)-front&&x[x.length-1-tail]===y[y.length-1-tail])tail++;x=x.slice(front,x.length-tail);y=y.slice(front,y.length-tail);if(x!==y)out.push({offset_utf16:ap+front,after_offset_utf16:bp+front,preimage:x,replacement:y});}
  for(const x of anchors){gap(A[x.a].start,B[x.b].start);ap=A[x.a].end;bp=B[x.b].end;}gap(a.length,b.length);return out;
 }
 function apply(text,ss){let out="",pos=0;for(const s of ss){if(s.offset_utf16<pos||text.slice(s.offset_utf16,s.offset_utf16+s.preimage.length)!==s.preimage)throw Error("correspondence preimage");out+=text.slice(pos,s.offset_utf16)+s.replacement;pos=s.offset_utf16+s.preimage.length;}return out+text.slice(pos);}
 function pair(label,before,after,context){
  const f=spans(before,after),r=f.map(s=>({offset_utf16:s.after_offset_utf16,after_offset_utf16:s.offset_utf16,preimage:s.replacement,replacement:s.preimage}));
  if(apply(before,f)!==after||apply(after,r)!==before)throw Error("whole bidirectional correspondence");
  return {label,context,offset_unit:"UTF16 code units in exact complete strings",before:{...H.pin(before),complete_utf8:before},after:{...H.pin(after),complete_utf8:after},forward:f,inverse:r,forward_exact:true,inverse_exact:true};
 }
 return {spans,apply,pair};
};