
let out={},delta={};for(const key of ["controller","tests","workflow"]){let s=I[key],d=[];function change(before,after,n){const count=s.split(before).length-1;if(count===0||(n!==undefined&&count!==n))throw Error(key+" count "+count+": "+before);s=s.split(before).join(after);d.push({before,after,count});}function optional(b,a){if(s.includes(b))change(b,a);}
 optional("e44680771ef84e9ac21ff60c273bb7a34bcef429","0382f5497e8824105c94d5fe58310c170c4cfaa5");
 optional("EighthBoundaryTrace","COneAOneEighthNonzero");change("e44680","0382f5");optional("E44680","0382F5");change("trace_firstentry","rootzero_firstentry");optional("TRACE","ROOTZERO");
 if(key==="controller"){
  change(I.oldMathPin,I.newMathPin,1);
  change('E["query_events"]==[6,0,12,6]','E["query_events"]==[2,0,4,2]',1);
  change('F["effective_provider_count"]==4 and F["fresh_context_files"]==11','F["effective_provider_count"]==84 and F["fresh_context_files"]==171',1);
  change('R["provider_count"]==4 and len(R["restored_accepted_objects"])==4','R["provider_count"]==84 and len(R["restored_accepted_objects"])==84',1);
  change('len(R["context_files"])==11','len(R["context_files"])==171',1);
  change('==[6,0,12,6]','==[2,0,4,2]',1);
  change('len(expected)==4','len(expected)==84',1);
  change('"provider_count":4,"context_files":11','"provider_count":84,"context_files":171',2);
 }else if(key==="tests"){
  change("trace_hosted_under_test","rootzero_hosted_under_test",1);change('"provider_count":4','"provider_count":84',2);
  change('range(11)','range(171)',1);change('"context_files":11','"context_files":171',1);
  change("four_pairs_eleven_files","eighty_four_pairs_171_files",1);
  change("],[6,12,6])","],[2,4,2])",1);change("],[4,2,6])","],[2,0,2])",1);
  change('len(self.report["restored_accepted_objects"]) == 4','len(self.report["restored_accepted_objects"]) == 84',1);
  change("trace_provider_input_validation","rootzero_provider_input_validation",1);
 }
 out[key]=s;delta[key]=d;
}return {...out,deltas:delta};
