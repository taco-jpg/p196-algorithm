function diagnoseFixedOlderPrefix(word){
 const E=makeRawColumnChoices(),rows=[];
 for(const growth of[0,1]){let states=[growth?9:0];const layers=[{depth:0,states:states.slice()}];for(let i=0;i<word.length;i++){const edges=[],next=new Set();for(const before of states)for(const[input,after]of E.choices(before,growth,word[i])){edges.push({before,input,after,output:word[i]});next.add(after);}states=[...next];layers.push({depth:i+1,output:word[i],states,edges});}
 rows.push({growth,layers,firstEmpty:layers.find(x=>x.states.length===0)?.depth});}
 return{status:"COMPUTATIONAL_LITERAL_CERTIFICATE_UNCOMPILED",word,rows,guardUsed:false,source:"Original makeRawColumnChoices semantics; every input0..18 and high carry0..1 is retained.",scope:"The fixed first20-column prefix only; no classification of other15-row histories."};
}
