function mapFields(currentHeader,fiveHeader,sixteenHeader){
 const compact=s=>s.replace(/\s+/g,"");
 function fields(header){
   const start=header.indexOf("Canonical (orbit 196 (k-1))");
   if(start<0)throw Error("Missing first actual-history field");
   const s=header.slice(start).trim(),out=[];
   let begin=0,depth=0;
   for(let p=0;p<s.length;p++){
     if("([{".includes(s[p]))depth++;
     if(")]}".includes(s[p]))depth--;
     if(s[p]==="∧"&&depth===0){out.push(s.slice(begin,p).trim());begin=p+1;}
   }
   if(depth!==0)throw Error("Unbalanced field expression");
   out.push(s.slice(begin).trim());return out;
 }
 const alpha=(s,map)=>s.replace(/\b[A-Za-z_][A-Za-z0-9_]*\b/g,x=>Object.hasOwn(map,x)?map[x]:x);
 const actual=fields(currentHeader),first=fields(fiveHeader),second=fields(sixteenHeader);
 const transformedFirst=first.map(s=>alpha(s,{r:"p1",s:"p2",h:"hFirst"}));
 const transformedSecond=second.map((s,index)=>{
   let t=alpha(s,{k:"(k-2)",W:"(W-1)",u:"(2+5*b)",d:"p2",r:"p3",s:"p4",t:"p5",v:"p6",z:"p7",h:"hLast"});
   const row=Math.floor(index/8)+1;
   t=t.replaceAll("(k-2)-"+row,"k-"+(row+2));
   if(row===5)t=t.replaceAll("(W-1)-1","W-2");
   return t;
 });
 const expected=[...transformedFirst,...transformedSecond];
 return {first_count:first.length,second_count:second.length,current_count:actual.length,
   fields:actual.map((field,n)=>({index:n+1,row:Math.floor(n/8)+1,field_type:["canonical","admissibility","total_carry","next_width","all_column_join","prefix","low_cuts","reflected_cuts"][n%8],actual:field,provider_transformed:expected[n],equal:compact(field)===compact(expected[n])})),
   original_first:first,original_second:second};
}
