function recover(previousText, receiptsText) {
  const state = JSON.parse(previousText);
  state.current_checkpoint_version = 145;
  state.latest_v145 = JSON.parse(receiptsText);
  return JSON.stringify(state, null, 2) + "\n";
}
