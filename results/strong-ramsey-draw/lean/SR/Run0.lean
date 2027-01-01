import SR.Table
namespace SR
theorem c0 : checkFrom tab M 0 64 = true := by decide +kernel
theorem c8 : checkFrom tab M 512 64 = true := by decide +kernel
theorem c16 : checkFrom tab M 1024 64 = true := by decide +kernel
theorem c24 : checkFrom tab M 1536 64 = true := by decide +kernel
theorem c32 : checkFrom tab M 2048 64 = true := by decide +kernel
theorem c40 : checkFrom tab M 2560 64 = true := by decide +kernel
theorem c48 : checkFrom tab M 3072 64 = true := by decide +kernel
theorem c56 : checkFrom tab M 3584 64 = true := by decide +kernel
theorem c64 : checkFrom tab M 4096 64 = true := by decide +kernel
theorem c72 : checkFrom tab M 4608 64 = true := by decide +kernel
theorem c80 : checkFrom tab M 5120 64 = true := by decide +kernel
theorem c88 : checkFrom tab M 5632 64 = true := by decide +kernel
theorem c96 : checkFrom tab M 6144 64 = true := by decide +kernel
theorem c104 : checkFrom tab M 6656 64 = true := by decide +kernel
theorem c112 : checkFrom tab M 7168 64 = true := by decide +kernel
theorem c120 : checkFrom tab M 7680 64 = true := by decide +kernel
end SR
