function focused598Premise(source) {
 const target = "wordPrefix(columnSumdL)6=[5,9,8,9+5*a,14-a,10*a+5*z]";
 const normalized = source.replace(/\s+/g,"");
 return {name:"actual598_retains_full_prefix_premise",pass:normalized.includes("(hp:"+target+"):"),qualification:"Whitespace-normalized exact hp binder; source is unchanged."};
}