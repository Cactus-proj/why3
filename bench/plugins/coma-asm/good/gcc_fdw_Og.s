#@ use int.Int
#@ use mach.asm.X86

.text

.global f

f:
#@ assume rdi   >  0
#@ assume i32_max >= sum 1 (rdi + 1)
        movq    $0, %rax
        mov   %rdi, %rcx
.L2:
#@ invariant 0 < rdi <= rcx
#@ invariant rax    = sum (rdi + 1) (rcx + 1)
#@ invariant i32_max >= sum  rdi      (rcx + 1)
#@ invariant i32_max >= sum  1        (rcx + 1)
        addq    %rdi, %rax
        subq    $1,   %rdi
        jne     .L2
# TODO @ assert let c = rdi at f in rax = sum 1 (c + 1)
#@ assert rax = sum 1 (rcx + 1)
        ret

