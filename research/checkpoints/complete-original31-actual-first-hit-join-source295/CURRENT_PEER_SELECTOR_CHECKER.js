function review295EarlierHighField(profile){
const structure=profile.match(/structure ProfiledRun[\s\S]*?(?=\n(?:theorem|\/--|end))/)?.[0]||"";
return {name:"earlier-high principle remains prior work",pass:profile.includes("theorem earlier_high_coefficient")&&/earlier_high\s*:\s*∀ j, j < k - 1 →/.test(structure),qualification:"ProfiledRun.earlier_high is the generated projection of the structure field, not a textual theorem declaration. The old public earlier_high_coefficient proof remains the supplier."};
}