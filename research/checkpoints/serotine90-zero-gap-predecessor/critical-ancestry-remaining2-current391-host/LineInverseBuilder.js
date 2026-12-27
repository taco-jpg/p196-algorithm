function exactLineEdits(before,after){
 const A=before.match(/[^\n]*\n|[^\n]+$/g)||[],B=after.match(/[^\n]*\n|[^\n]+$/g)||[];
 const matches=[];
 function scan(a0,a1,b0,b1){
  while(a0<a1&&b0<b1&&A[a0]===B[b0]){matches.push([a0++,b0++]);}
  const tail=[];
  while(a0<a1&&b0<b1&&A[a1-1]===B[b1-1])tail.push([--a1,--b1]);
  if(a0<a1&&b0<b1){
   const ca=new Map(),cb=new Map();
   for(let a=a0;a<a1;a++)ca.set(A[a],ca.has(A[a])?-1:a);
   for(let b=b0;b<b1;b++)cb.set(B[b],cb.has(B[b])?-1:b);
   const pairs=[];
   for(let a=a0;a<a1;a++)if(ca.get(A[a])===a&&cb.has(A[a])&&cb.get(A[a])>=0)pairs.push([a,cb.get(A[a])]);
   if(pairs.length){
    const ends=[],prev=new Array(pairs.length).fill(-1);
    for(let i=0;i<pairs.length;i++){
     let lo=0,hi=ends.length;
     while(lo<hi){const m=(lo+hi)>>1;if(pairs[ends[m]][1]<pairs[i][1])lo=m+1;else hi=m;}
     if(lo)prev[i]=ends[lo-1];ends[lo]=i;
    }
    const anchors=[];let i=ends[ends.length-1];while(i>=0){anchors.push(pairs[i]);i=prev[i];}anchors.reverse();
    let aa=a0,bb=b0;
    for(const [x,y]of anchors){scan(aa,x,bb,y);matches.push([x,y]);aa=x+1;bb=y+1;}
    scan(aa,a1,bb,b1);
   }
  }
  matches.push(...tail.reverse());
 }
 scan(0,A.length,0,B.length);
 const ao=[0],bo=[0];for(const s of A)ao.push(ao[ao.length-1]+s.length);for(const s of B)bo.push(bo[bo.length-1]+s.length);
 const edits=[];let x=0,y=0;
 for(const [a,b]of [...matches,[A.length,B.length]]){
  if(a>x||b>y)edits.push({before_offset:ao[x],after_offset:bo[y],removed:A.slice(x,a).join(""),inserted:B.slice(y,b).join("")});
  x=a+1;y=b+1;
 }
 let f=before;
 for(const e of [...edits].reverse()){
  if(f.slice(e.before_offset,e.before_offset+e.removed.length)!==e.removed)throw Error("Forward span mismatch");
  f=f.slice(0,e.before_offset)+e.inserted+f.slice(e.before_offset+e.removed.length);
 }
 if(f!==after)throw Error("Forward whole mismatch");
 let r=after;
 for(const e of [...edits].reverse()){
  if(r.slice(e.after_offset,e.after_offset+e.inserted.length)!==e.inserted)throw Error("Reverse span mismatch");
  r=r.slice(0,e.after_offset)+e.removed+r.slice(e.after_offset+e.inserted.length);
 }
 if(r!==before)throw Error("Reverse whole mismatch");
 return edits;
}