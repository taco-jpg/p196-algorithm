return function deriveExactSourceSpans(old, now, pinText) {
  const a=old.match(/[^\n]*\n|[^\n]+$/g)||[], b=now.match(/[^\n]*\n|[^\n]+$/g)||[];
  const table=Array.from({length:a.length+1},()=>new Uint16Array(b.length+1));
  for(let i=a.length-1;i>=0;i--)for(let j=b.length-1;j>=0;j--)
    table[i][j]=a[i]===b[j]?table[i+1][j+1]+1:Math.max(table[i+1][j],table[i][j+1]);
  let i=0,j=0,oi=0,nj=0,start=null;const hunks=[];
  function close(){if(start){hunks.push({...start,old_end:oi,new_end:nj,old:old.slice(start.old_start,oi),new:now.slice(start.new_start,nj)});start=null;}}
  while(i<a.length||j<b.length){
    if(i<a.length&&j<b.length&&a[i]===b[j]){close();oi+=a[i++].length;nj+=b[j++].length;}
    else{if(!start)start={old_start:oi,new_start:nj};if(j<b.length&&(i===a.length||table[i][j+1]>=table[i+1][j]))nj+=b[j++].length;else oi+=a[i++].length;}
  }close();
  let forward=old;
  for(const p of [...hunks].reverse()){if(forward.slice(p.old_start,p.old_end)!==p.old)throw Error('Exact old span');forward=forward.slice(0,p.old_start)+p.new+forward.slice(p.old_end);}
  let reverse=now;
  for(const p of [...hunks].reverse()){if(reverse.slice(p.new_start,p.new_end)!==p.new)throw Error('Exact new span');reverse=reverse.slice(0,p.new_start)+p.old+reverse.slice(p.new_end);}
  if(forward!==now||reverse!==old)throw Error('Source span roundtrip');
  return {schema:'p196-exact-source-span-derivative-v1',parent:pinText(old),derived:pinText(now),operation_count:hunks.length,patches:hunks,exact_forward:true,exact_inverse:true,unit:'UTF-16 string offsets over these ASCII operational sources',subject_execution:false};
};
