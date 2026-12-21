let clicks = 0
document.addEventListener('click', () => {
  clicks++
  document.title = String(clicks)
})
