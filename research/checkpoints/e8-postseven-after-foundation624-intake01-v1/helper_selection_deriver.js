function existingHelperSelectionInverse(before,after,G){
 const a=before.split("\n"),b=after.split("\n");if(a.length!==b.length)throw Error("helper line count");let t=before;const groups=[];
 for(let n=0;n<a.length;n++)if(a[n]!==b[n]){const pos=t.indexOf(a[n]);if(pos<0||t.indexOf(a[n],pos+1)>=0)throw Error("nonunique helper line");const prior=G.textPin(t);t=t.slice(0,pos)+b[n]+t.slice(pos+a[n].length);groups.push({name:"existing_selected_literal_line_"+(n+1),old:a[n],new:b[n],occurrences:1,regions:[{before_start_utf16:pos,after_start_utf16:pos}],before:prior,after:G.textPin(t)});}
 if(t!==after)throw Error("selected helper reproduction");
 return{before:G.textPin(before),after:G.textPin(after),groups,group_count:groups.length,region_count:groups.length,complete_forward_and_reverse:true,classification:"SELECTED_ALREADY_EXECUTED_HELPER_NO_NEW_BODY_AUTHORSHIP"};
}
