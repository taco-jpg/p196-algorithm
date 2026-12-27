function compareClassMethodSpans(beforeText,afterText,H) {
 function extract(text) {
  const lines=text.split('\n'),out={};
  for(let i=0;i<lines.length;i++){
   const m=/^    def ([A-Za-z_][A-Za-z_0-9]*)\(/.exec(lines[i]);if(!m)continue;
   let j=i+1;while(j<lines.length&&(!lines[j]||/^        /.test(lines[j])))j++;
   out[m[1]]=lines.slice(i,j).join('\n');
  }
  return out;
 }
 const before=extract(beforeText),after=extract(afterText),checks=[],spans=[];
 for(const [name,raw] of Object.entries(before))if(raw===after[name]){
  checks.push({id:'unchanged_restorer_method:'+name,pass:true});
  spans.push({path:'restore_inputs.py',name,...H.identifyRaw(raw)});
 }
 return {checks,spans,subject_calls:0,old_validator_replays:0};
}
return compareClassMethodSpans;
