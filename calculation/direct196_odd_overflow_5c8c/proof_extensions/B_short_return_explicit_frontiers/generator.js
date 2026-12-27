function buildShortExplicitFrontier(cases,frontiers,helper){
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 const list=xs=>"["+xs.join(",")+"]";
 const specs=[
  {name:"six_growing_W_m5",tag:"cw6",start:"sixGrowingWInitial"},
  {name:"nine_nongrowing_W_m5",tag:"cw9",start:"ninthInitial 0 0 1"},
  {name:"eleven_growing_W_m4",tag:"cw11",start:"eleventhInitial 1 0 0 1"}];
 let source=helper+"\n";const meta=[];
 for(const spec of specs){
  const c=cases.find(x=>x.name===spec.name),g=spec.tag+"_growth",n=c.word.length;
  source+="private def "+g+" : List Nat := "+list(c.growth)+"\n\n";
  source+="private def "+spec.tag+"_s0 : List (List State) := ["+spec.start+"]\n\n";
  const chunksByStage=[[]],stageCounts=[1];
  for(let stage=1;stage<=n;stage++){
   const words=frontiers[spec.name][stage-1].states.map(r=>r[0]),chunks=[];stageCounts.push(words.length);
   for(let begin=0;begin<words.length;begin+=8){
    const key=spec.tag+"_s"+stage+"_c"+chunks.length,part=words.slice(begin,begin+8);
    const rows=part.map(w=>list(Array.from(w,ch=>alphabet.indexOf(ch))));
    source+="private def "+key+" : List (List State) :=\n  ["+rows.join(",\n   ")+"]"+".map (cachedRow "+g+")\n\n";
    chunks.push(key);
   }
   source+="private def "+spec.tag+"_s"+stage+" : List (List State) :=\n  "+(chunks.length?chunks.join(" ++ "):"[]")+"\n\n";
   chunksByStage.push(chunks);
  }
  let certificates=0;
  for(let stage=0;stage<n;stage++){
   const from=spec.tag+"_s"+stage,to=spec.tag+"_s"+(stage+1),parts=stage===0?[from]:chunksByStage[stage],proofs=[];
   for(let k=0;k<parts.length;k++){
    const name=spec.tag+"_check"+stage+"_"+k;proofs.push(name);certificates++;
    source+="private theorem "+name+" :\n    coverCheck "+c.word[stage]+" "+parts[k]+" "+to+"=true := by\n  decide +kernel\n\n";
   }
   source+="private theorem "+spec.tag+"_cover"+stage+" :\n    coverCheck "+c.word[stage]+" "+from+" "+to+"=true := by\n";
   if(stage===0)source+="  exact "+proofs[0]+"\n\n";
   else source+="  simp only ["+from+",coverCheck_append,"+proofs.join(",")+"]\n\n";
  }
  source+="private theorem "+spec.tag+"_tail"+n+" : runOutputs [] "+spec.tag+"_s"+n+"=[] := by rfl\n\n";
  for(let stage=n-1;stage>=0;stage--){
   source+="private theorem "+spec.tag+"_tail"+stage+" :\n    runOutputs "+list(c.word.slice(stage))+" "+spec.tag+"_s"+stage+"=[] := by\n";
   source+="  exact empty_of_cover "+c.word[stage]+" "+list(c.word.slice(stage+1))+" "+spec.tag+"_s"+stage+" "+spec.tag+"_s"+(stage+1)+"\n    "+spec.tag+"_cover"+stage+" "+spec.tag+"_tail"+(stage+1)+"\n\n";
  }
  meta.push({name:spec.name,growth:c.growth,word:c.word,frontier_counts:stageCounts,chunk_size:8,certificates});
 }
 return{source,meta};
}
